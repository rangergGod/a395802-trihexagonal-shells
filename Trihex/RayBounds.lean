import Trihex.Crossing
import Trihex.WalkStrip
import Trihex.Compression

namespace Trihex.Crossing
open Lower

inductive Side where
  | minX | maxX | minY | maxY | minZ | maxZ

def Side.contains : Side → Int → Int → Prop
  | .minX,x,_ => 0 ≤ x
  | .maxX,x,_ => x ≤ 0
  | .minY,_,y => 0 ≤ y
  | .maxY,_,y => y ≤ 0
  | .minZ,x,y => 0 ≤ x+y
  | .maxZ,x,y => x+y ≤ 0

/-- In a single closed axial half-plane avoiding the query, crossing parity
is the difference of a potential on the two vertices. -/
def Side.potential : Side → Int → Int → Nat
  | .minX,_,y | .minZ,_,y => if y ≤ 0 then 1 else 0
  | .minY,x,y => if y=0 ∧ 0<x then 1 else 0
  | _,_,_ => 0

set_option maxHeartbeats 2000000

private theorem translate (q a b t : Site) :
    weight (q.1+t.1,q.2+t.2) (a.1+t.1,a.2+t.2) (b.1+t.1,b.2+t.2) = weight q a b := by
  have sub (i j k : Int) : i+k-(j+k)=i-j := by omega
  simp [weight,right,sub]

private theorem edge_rule (s : Side) (d : Direction) (x y : Int)
    (grid : x%3=y%3) (a : x≠0 ∨ y≠0)
    (b : x+3*dx d≠0 ∨ y+3*dy d≠0)
    (ha : s.contains x y) (hb : s.contains (x+3*dx d) (y+3*dy d)) :
    weight (8,1) (scaled (x,y)) (scaled (x+3*dx d,y+3*dy d)) % 2 =
    (s.potential x y + s.potential (x+3*dx d) (y+3*dy d)) % 2 := by
  have f (u v : Int) : u+v-u=v := by omega
  have g (u v : Int) : u-(u+v) = -v := by omega
  cases d <;> cases s <;>
    simp [dx,dy,Side.contains,Side.potential,weight,right,scaled,Int.mul_add,f,g] at *
  all_goals repeat' split
  all_goals omega


open Compression

def relative (c : Cell) (v : Site) : Site := (3*v.1-(center c).1,3*v.2-(center c).2)

def siteWeight (c : Cell) (a b : Site) : Nat := weight (query c) (sitePoint a) (sitePoint b)

private theorem rel_grid (c : Cell) (v : Site) :
    (relative c v).1%3=(relative c v).2%3 := by
  obtain ⟨x,y⟩ := v
  cases c <;> rename_i o <;> obtain ⟨u,w⟩ := o <;> simp only [relative,center] <;> omega

private theorem rel_avoids {c : Cell} {v : Site} (h : c ≠ .site v) :
    (relative c v).1≠0 ∨ (relative c v).2≠0 := by
  obtain ⟨x,y⟩ := v
  cases c with
  | site a =>
    obtain ⟨u,w⟩ := a
    have hh : ¬ (u=x ∧ w=y) := by rintro ⟨rfl,rfl⟩; exact h rfl
    simp only [relative,center]; omega
  | up a | down a =>
    obtain ⟨u,w⟩ := a
    simp only [relative,center]; omega

theorem normalized_weight (c : Cell) (a b : Site) :
    siteWeight c a b = weight (8,1) (scaled (relative c a)) (scaled (relative c b)) := by
  let off := scaled (center c)
  have h := translate (8,1) (scaled (relative c a)) (scaled (relative c b)) off
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  have addSub (u v : Int) : u+(v-u)=v := by omega
  simpa [siteWeight,query,scaled,relative,off,sitePoint,center,Int.mul_sub,Int.add_comm,addSub] using h

theorem rel_step (c : Cell) (v : Site) (d : Direction) :
    relative c (step d v) = ((relative c v).1+3*dx d,(relative c v).2+3*dy d) := by
  apply Prod.ext <;> simp only [relative,step] <;> omega

def Visited (o : Site) (ds : List Direction) (v : Site) : Prop :=
  v ∈ sources o ds ∨ v = finish o ds

theorem visited_origin (o : Site) (ds : List Direction) : Visited o ds o := by
  cases ds <;> simp [Visited,sources,finish]

private theorem edge_telescope (c : Cell) (s : Side) (o : Site) (ds : List Direction)
    (avoid : ∀ v, Visited o ds v → c ≠ .site v)
    (half : ∀ v, Visited o ds v → s.contains (relative c v).1 (relative c v).2) :
    CycleExtraction.weight (siteWeight c) (sources o ds) (finish o ds) % 2 =
    (s.potential (relative c o).1 (relative c o).2 +
     s.potential (relative c (finish o ds)).1 (relative c (finish o ds)).2) % 2 := by
  induction ds generalizing o with
  | nil => simp [sources,finish,CycleExtraction.weight]; omega
  | cons d ds ih =>
    have larger (v : Site) (h : Visited (step d o) ds v) : Visited o (d::ds) v := by
      simpa [Visited,sources,finish] using h.imp_left (List.mem_cons_of_mem _)
    have t := ih (step d o) (fun v hv => avoid v (larger _ hv)) (fun v hv => half v (larger _ hv))
    have aa := rel_avoids (avoid o (visited_origin _ _))
    have bb := rel_avoids (avoid (step d o) (larger _ (visited_origin _ _)))
    have ha := half o (visited_origin _ _)
    have hb := half (step d o) (larger _ (visited_origin _ _))
    rw [rel_step] at bb hb
    have e := edge_rule s d _ _ (rel_grid c o) aa bb ha hb
    rw [←rel_step,←normalized_weight] at e
    simp only [sources,finish,CycleExtraction.weight,sources_head]
    simp only [rel_step] at t
    omega

/-- Absolute coordinate bounds for every vertex, including the return vertex. -/
theorem visited_bounds {o v : Site} {ds : List Direction} (h : Visited o ds v) :
    (project dx ds).lo ≤ v.1-o.1 ∧ v.1-o.1 ≤ (project dx ds).hi ∧
    (project dy ds).lo ≤ v.2-o.2 ∧ v.2-o.2 ≤ (project dy ds).hi ∧
    (project dz ds).lo ≤ v.1+v.2-o.1-o.2 ∧ v.1+v.2-o.1-o.2 ≤ (project dz ds).hi := by
  induction ds generalizing o with
  | nil =>
    have eq : v=o := by simpa [Visited,sources,finish] using h
    subst v
    simp only [project]
    omega
  | cons d ds ih =>
    have hv : v=o ∨ Visited (step d o) ds v := by
      simpa [Visited,sources,finish,or_assoc] using h
    rcases hv with rfl | hv
    · simp only [project]; omega
    · have := ih hv
      simp only [project,step,dz] at *
      omega

/-- If the ray crosses a closed lattice walk an odd number of times, the
unperturbed cell center lies strictly between both extrema in all three
axial projections. The walk may touch itself or repeat vertices. -/
theorem strictlyInside_of_odd (o : Site) (ds : List Direction) (c : Cell)
    (closed : finish o ds = o)
    (avoid : ∀ v, Visited o ds v → c ≠ .site v)
    (odd : CycleExtraction.weight (siteWeight c) (sources o ds) o % 2 = 1) :
    WalkStrip.strictlyInside o ds c := by
  have positive (s : Side) (half : ∀ v, Visited o ds v →
      s.contains (relative c v).1 (relative c v).2) : False := by
    have t := edge_telescope c s o ds avoid half
    rw [closed] at t
    omega
  have eq : WalkStrip.relativeCenter o c =
      ((center c).1-3*o.1,(center c).2-3*o.2) := by
    cases c <;> rename_i u <;> obtain ⟨x,y⟩ := u <;>
      apply Prod.ext <;> simp only [WalkStrip.relativeCenter,center] <;> omega
  simp only [WalkStrip.strictlyInside,eq]
  constructor
  · apply Classical.byContradiction; intro bad
    apply positive .minX; intro v hv; have := visited_bounds hv
    simp only [Side.contains,relative]; omega
  constructor
  · apply Classical.byContradiction; intro bad
    apply positive .maxX; intro v hv; have := visited_bounds hv
    simp only [Side.contains,relative]; omega
  constructor
  · apply Classical.byContradiction; intro bad
    apply positive .minY; intro v hv; have := visited_bounds hv
    simp only [Side.contains,relative]; omega
  constructor
  · apply Classical.byContradiction; intro bad
    apply positive .maxY; intro v hv; have := visited_bounds hv
    simp only [Side.contains,relative]; omega
  constructor
  · apply Classical.byContradiction; intro bad
    apply positive .minZ; intro v hv; have := visited_bounds hv
    simp only [Side.contains,relative]; omega
  · apply Classical.byContradiction; intro bad
    apply positive .maxZ; intro v hv; have := visited_bounds hv
    simp only [Side.contains,relative]; omega

end Trihex.Crossing
