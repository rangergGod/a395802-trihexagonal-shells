import Trihex.Model
import Trihex.Circle

/-!
# Twelve angular sectors about a lattice site

Even labels identify a positive lattice ray, odd labels the open sectors between
consecutive rays. The site at the chosen origin is assigned zero by convention;
the local step theorem explicitly excludes this site.
-/
namespace Trihex.Sectors

def angle (x y : Int) : Fin 12 :=
  if 0 < y then
    if 0 < x then 1 else if x = 0 then 2 else
    if 0 < x+y then 3 else if x+y = 0 then 4 else 5
  else if y = 0 then
    if x < 0 then 6 else 0
  else
    if x < 0 then 7 else if x = 0 then 8 else
    if x+y < 0 then 9 else if x+y = 0 then 10 else 11

/-- Coordinates are multiplied by three so that all face barycentres are
    represented by integers. -/
def label (o : Site) : Cell → Fin 12
  | .site (x,y) => angle (3*(x-o.1)) (3*(y-o.2))
  | .up (x,y)   => angle (3*(x-o.1)+1) (3*(y-o.2)+1)
  | .down (x,y) => angle (3*(x-o.1)+2) (3*(y-o.2)+2)

set_option maxHeartbeats 4000000 in
private theorem point_near (x y a b : Int) (hne : x ≠ 0 ∨ y ≠ 0)
    (hx₁ : 3*x-2 ≤ a) (hx₂ : a ≤ 3*x+2)
    (hy₁ : 3*y-2 ≤ b) (hy₂ : b ≤ 3*y+2)
    (hz₁ : 3*(x+y)-2 ≤ a+b) (hz₂ : a+b ≤ 3*(x+y)+2) :
    Circle.Near (angle (3*x) (3*y)) (angle a b) := by
  unfold angle
  repeat' first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr rfl)
    | (exfalso; omega)
    | split

private theorem separate (x y a b : Int) (h : (x,y) ≠ (a,b)) :
    x-a ≠ 0 ∨ y-b ≠ 0 := by
  by_cases hx : x = a
  · have hy : y ≠ b := fun e => h (Prod.ext hx e)
    omega
  · omega

private theorem near_up {o v w : Site} (hne : v ≠ o) (h : upCorner v w) :
    Circle.Near (label o (.site v)) (label o (.up w)) := by
  rcases o with ⟨ox,oy⟩
  rcases w with ⟨wx,wy⟩
  rcases h with rfl|rfl|rfl <;>
    simp only [label] <;> apply point_near <;>
    first | exact separate _ _ _ _ hne | omega

private theorem near_down {o v w : Site} (hne : v ≠ o) (h : downCorner v w) :
    Circle.Near (label o (.site v)) (label o (.down w)) := by
  rcases o with ⟨ox,oy⟩
  rcases w with ⟨wx,wy⟩
  rcases h with rfl|rfl|rfl <;>
    simp only [label] <;> apply point_near <;>
    first | exact separate _ _ _ _ hne | omega

private theorem flip_near {a b : Fin 12} (h : Circle.Near a b) : Circle.Near b a := by
  rcases h with h|h|h
  · exact .inl h.symm
  · exact .inr (.inr h)
  · exact .inr (.inl h)

/-- Traversing an incidence edge away from the center changes the sector by
    either zero or one cyclic step. -/
theorem near_of_adj {o : Site} {a b : Cell}
    (ha : a ≠ .site o) (hb : b ≠ .site o) (h : Adj a b) :
    Circle.Near (label o a) (label o b) := by
  cases a <;> cases b <;> try contradiction
  · exact near_up (fun e => ha (congrArg Cell.site e)) h
  · exact near_down (fun e => ha (congrArg Cell.site e)) h
  · exact flip_near (near_up (fun e => hb (congrArg Cell.site e)) h)
  · exact flip_near (near_down (fun e => hb (congrArg Cell.site e)) h)

theorem walk_labels {o : Site} {ss : List Cell} {a b : Cell}
    (avoid : .site o ∉ ss) (path : Within (regionOf ss) a b) :
    Circle.Walk (· ∈ ss.map (label o)) (label o a) (label o b) := by
  induction path with
  | refl h => exact .refl (List.mem_map.mpr ⟨_,h,rfl⟩)
  | snoc prev step hc ih =>
    have stay {v : Cell} (hv : regionOf ss v) : v ≠ .site o := fun eq => avoid (eq ▸ hv)
    exact ih.snoc (near_of_adj (stay prev.finish) (stay hc) step)
      (List.mem_map.mpr ⟨_,hc,rfl⟩)

/-- A connected finite shell that avoids the origin maps to a connected set of
    cyclic angular labels, including when several cells map to the same label. -/
theorem connected_labels {o : Site} {ss : List Cell}
    (avoid : .site o ∉ ss) (hc : Connected (regionOf ss)) :
    ∀ i, i ∈ ss.map (label o) → ∀ j, j ∈ ss.map (label o) →
      Circle.Walk (· ∈ ss.map (label o)) i j := by
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  exact walk_labels avoid (hc _ ha _ hb)


end Trihex.Sectors

