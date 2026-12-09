import Trihex.RayBounds

namespace Trihex.Crossing
open Lower Compression

private def NeighborTip (u v : Int) : Prop :=
  (u=1 ∧ v=1) ∨ (u= -2 ∧ v=1) ∨ (u=1 ∧ v= -2) ∨
  (u= -1 ∧ v= -1) ∨ (u=2 ∧ v= -1) ∨ (u= -1 ∧ v=2)

private def rowPotential (v x y : Int) : Nat := if v<0 ∧ y=0 ∧ 0<x then 1 else 0

set_option maxHeartbeats 3500000

private theorem tip_rule (d : Direction) (x y u v : Int) (h : NeighborTip u v)
    (a : x≠0 ∨ y≠0) (b : x+dx d≠0 ∨ y+dy d≠0) :
    (weight (8,1) (scaled (3*x,3*y)) (scaled (3*x+3*dx d,3*y+3*dy d)) +
     weight (8,1) (scaled (3*x-u,3*y-v)) (scaled (3*x-u+3*dx d,3*y-v+3*dy d))) % 2 =
    (rowPotential v x y + rowPotential v (x+dx d) (y+dy d)) % 2 := by
  have f (i j : Int) : i+j-i=j := by omega
  have g (i j : Int) : i-(i+j) = -j := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals cases d <;> simp [dx,dy,rowPotential,weight,right,scaled,Int.mul_add,f,g] at *
  all_goals repeat' split
  all_goals omega

private def offset (o : Site) (c : Cell) : Site := ((center c).1-3*o.1,(center c).2-3*o.2)

private theorem tip_of_adj {o : Site} {c : Cell} (adj : Adj (.site o) c) :
    NeighborTip (offset o c).1 (offset o c).2 := by
  obtain ⟨x,y⟩ := o
  cases c <;> rename_i w <;> obtain ⟨u,v⟩ := w <;>
    simp only [Adj,upCorner,downCorner,Prod.mk.injEq,NeighborTip,offset,center] at * <;> omega

private def rowBit (o : Site) (c : Cell) (v : Site) : Nat :=
  rowPotential (offset o c).2 (v.1-o.1) (v.2-o.2)

private theorem local_transport {o : Site} {c : Cell} (adj : Adj (.site o) c)
    (d : Direction) (a : Site) (ha : a≠o) (hb : step d a≠o) :
    (siteWeight (.site o) a (step d a) + siteWeight c a (step d a)) % 2 =
    (rowBit o c a + rowBit o c (step d a)) % 2 := by
  let x := a.1-o.1
  let y := a.2-o.2
  let u := (offset o c).1
  let v := (offset o c).2
  have aa : x≠0 ∨ y≠0 := by
    apply Classical.byContradiction; intro bad; apply ha
    apply Prod.ext <;> dsimp [x,y] at * <;> omega
  have bb : x+dx d≠0 ∨ y+dy d≠0 := by
    apply Classical.byContradiction; intro bad; apply hb
    apply Prod.ext <;> dsimp [x,y,step] at * <;> omega
  have t := tip_rule d x y u v (tip_of_adj adj) aa bb
  have rad : relative (.site o) a = (3*x,3*y) := by
    obtain ⟨i,j⟩ := o
    apply Prod.ext <;> simp only [relative,center,x,y] <;> omega
  have face : relative c a = (3*x-u,3*y-v) := by
    apply Prod.ext <;> simp only [relative,x,y,u,v,offset] <;> omega
  have stx : (step d a).1-o.1=x+dx d := by dsimp [x,step]; omega
  have sty : (step d a).2-o.2=y+dy d := by dsimp [y,step]; omega
  simpa only [normalized_weight,rel_step,rad,face,rowBit,stx,sty,x,y,u,v] using t

private theorem path_transport {o : Site} {c : Cell} (adj : Adj (.site o) c) (a : Site)
    (ds : List Direction) (avoid : ∀ w, Visited a ds w → w≠o) :
    (CycleExtraction.weight (siteWeight (.site o)) (sources a ds) (finish a ds) +
     CycleExtraction.weight (siteWeight c) (sources a ds) (finish a ds)) % 2 =
    (rowBit o c a + rowBit o c (finish a ds)) % 2 := by
  induction ds generalizing a with
  | nil => simp [sources,finish,CycleExtraction.weight]; omega
  | cons d ds ih =>
    have larger (v : Site) (h : Visited (step d a) ds v) : Visited a (d::ds) v := by
      simpa [Visited,sources,finish] using h.imp_left (List.mem_cons_of_mem _)
    have t := ih (step d a) (fun w hw => avoid w (larger _ hw))
    have edge := local_transport adj d a (avoid a (visited_origin _ _))
      (avoid (step d a) (larger _ (visited_origin _ _)))
    simp only [sources,finish,CycleExtraction.weight,sources_head]
    omega

def winding (a : Site) (ds : List Direction) (c : Cell) : Nat :=
  CycleExtraction.weight (siteWeight c) (sources a ds) a % 2

theorem winding_at_neighbor {o : Site} {c : Cell} (adj : Adj (.site o) c)
    (a : Site) (ds : List Direction) (closed : finish a ds = a)
    (avoid : ∀ w, Visited a ds w → w≠o) : winding a ds (.site o) = winding a ds c := by
  have t := path_transport adj a ds avoid
  rw [closed] at t
  unfold winding
  omega

/-- An entire connected cell region disjoint from the lattice walk has
constant odd-even winding number. Only its lattice sites need be avoided. -/
theorem winding_within {H : Region} {x y : Cell} (path : Within H x y)
    (a : Site) (ds : List Direction) (closed : finish a ds = a)
    (avoid : ∀ v, Visited a ds v → ¬ H (.site v)) : winding a ds x = winding a ds y := by
  induction path with
  | refl _ => rfl
  | @snoc u v prev adj hv ih =>
    apply ih.trans
    have hu := prev.finish
    have away (o : Site) (ho : H (.site o)) (w : Site) (hw : Visited a ds w) : w≠o :=
      fun eq => avoid w hw (eq ▸ ho)
    cases u with
    | site o => exact winding_at_neighbor adj a ds closed (away o hu)
    | up u | down u =>
      cases v with
      | site o => exact (winding_at_neighbor (adj_symm adj) a ds closed (away o hv)).symm
      | up _ | down _ => exact False.elim adj

/-- A single odd query at any hole cell yields strict three-axis containment
for every cell in that same connected hole. -/
theorem region_strictlyInside {H : Region} (conn : Connected H) (a : Site)
    (ds : List Direction) (closed : finish a ds = a)
    (avoid : ∀ v, Visited a ds v → ¬ H (.site v))
    {c : Cell} (hc : H c) (odd : winding a ds c = 1) :
    ∀ v, H v → WalkStrip.strictlyInside a ds v := by
  intro v hv
  have eq := winding_within (conn c hc v hv) a ds closed avoid
  apply strictlyInside_of_odd a ds v closed
  · rintro w hw rfl
    exact avoid w hw hv
  · exact eq.symm.trans odd

end Trihex.Crossing
