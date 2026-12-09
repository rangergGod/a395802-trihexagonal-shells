import Trihex.StripTopology

/-!
# The cyclic boundary of a proper axial hexagon

Integer indices 0 through p-1 start at (d,0) and travel counterclockwise.
Each of the six sides contains its initial vertex and omits its terminal
vertex. The inverse and the unit-step statement include the six corners
and the wrap from p-1 to zero.
-/

namespace Trihex.StripTopology.Hexagon

variable (B : Hexagon)

def perimeter : Int := 2*B.a+2*B.b-B.d-B.e

theorem perimeter_pos : 0 < B.perimeter := by
  have hp := B.proper
  unfold perimeter
  omega

def c₁ : Int := B.a-B.d
def c₂ : Int := B.a+B.b-B.d-B.e
def c₃ : Int := B.a+B.b-B.d
def c₄ : Int := 2*B.a+B.b-B.d-B.e
def c₅ : Int := 2*B.a+2*B.b-2*B.d-B.e

def boundarySite (i : Int) : Site :=
  if i < B.c₁ then (B.d+i,0)
  else if i < B.c₂ then (B.a,i-B.c₁)
  else if i < B.c₃ then (B.a-(i-B.c₂), B.b-B.e+(i-B.c₂))
  else if i < B.c₄ then (B.a-B.e-(i-B.c₃), B.b)
  else if i < B.c₅ then (0,B.b-(i-B.c₄))
  else (i-B.c₅, B.d-(i-B.c₅))

def boundaryIndex (x y : Int) : Int :=
  if y=0 ∧ x<B.a then x-B.d
  else if x=B.a ∧ y<B.b-B.e then B.c₁+y
  else if x+y=B.a+B.b-B.e ∧ y<B.b then B.c₂+B.a-x
  else if y=B.b ∧ 0<x then B.c₃+B.a-B.e-x
  else if x=0 ∧ B.d<y then B.c₄+B.b-y
  else B.c₅+x

def onBoundary (v : Site) : Prop := B.closed v.1 v.2 ∧ ¬ B.strict v.1 v.2

set_option maxHeartbeats 1600000

theorem boundarySite_mem (i : Int) (hi : 0 ≤ i) (hp : i < B.perimeter) :
    B.onBoundary (B.boundarySite i) := by
  have h := B.proper
  unfold boundarySite
  repeat' split
  all_goals simp only [onBoundary,closed,strict,c₁,c₂,c₃,c₄,c₅,perimeter] at * <;> omega

theorem boundaryIndex_bounds (x y : Int) (h : B.onBoundary (x,y)) :
    0 ≤ B.boundaryIndex x y ∧ B.boundaryIndex x y < B.perimeter := by
  have hp := B.proper
  unfold boundaryIndex
  repeat' split
  all_goals simp only [onBoundary,closed,strict,c₁,c₂,c₃,c₄,c₅,perimeter] at * <;> omega

theorem boundaryIndex_site (i : Int) (hi : 0 ≤ i) (hp : i < B.perimeter) :
    B.boundaryIndex (B.boundarySite i).1 (B.boundarySite i).2 = i := by
  have h := B.proper
  unfold boundarySite
  repeat' split
  all_goals dsimp only [boundaryIndex]
  all_goals repeat' split
  all_goals simp [c₁,c₂,c₃,c₄,c₅,perimeter] at * <;> omega

theorem boundarySite_index (x y : Int) (h : B.onBoundary (x,y)) :
    B.boundarySite (B.boundaryIndex x y) = (x,y) := by
  have hp := B.proper
  unfold boundaryIndex
  repeat' split
  all_goals unfold boundarySite
  all_goals repeat' split
  all_goals apply Prod.ext <;> simp only [onBoundary,closed,strict,c₁,c₂,c₃,c₄,c₅] at * <;> omega

def boundaryNext (i : Int) : Int := if i+1 < B.perimeter then i+1 else 0

def axialUnit (v w : Site) : Prop :=
  (w.1=v.1+1 ∧ w.2=v.2) ∨ (w.1=v.1 ∧ w.2=v.2+1) ∨
  (w.1=v.1-1 ∧ w.2=v.2+1) ∨ (w.1=v.1-1 ∧ w.2=v.2) ∨
  (w.1=v.1 ∧ w.2=v.2-1) ∨ (w.1=v.1+1 ∧ w.2=v.2-1)

theorem boundary_successor_unit (i : Int) (hi : 0 ≤ i) (hp : i < B.perimeter) :
    axialUnit (B.boundarySite i) (B.boundarySite (B.boundaryNext i)) := by
  have h := B.proper
  unfold boundaryNext
  split <;> unfold boundarySite
  all_goals repeat' split
  all_goals simp [axialUnit,c₁,c₂,c₃,c₄,c₅,perimeter] at * <;> omega

/-- The fixed boundary-site enumeration used to index a shell certificate. -/
def wallSite (i : Fin B.perimeter.toNat) : Site := B.boundarySite i.val

theorem wallSite_injective {i j : Fin B.perimeter.toNat} (h : B.wallSite i = B.wallSite j) :
    i=j := by
  have hi := i.isLt
  have hj := j.isLt
  have eq := congrArg (fun v : Site => B.boundaryIndex v.1 v.2) h
  change B.boundaryIndex (B.boundarySite i.val).1 (B.boundarySite i.val).2 =
    B.boundaryIndex (B.boundarySite j.val).1 (B.boundarySite j.val).2 at eq
  rw [B.boundaryIndex_site _ (by omega) (by omega),B.boundaryIndex_site _ (by omega) (by omega)] at eq
  apply Fin.ext
  omega

theorem mem_boundary_iff (v : Site) : B.onBoundary v ↔ ∃ i, B.wallSite i = v := by
  obtain ⟨x,y⟩ := v
  constructor
  · intro h
    have hi := B.boundaryIndex_bounds _ _ h
    refine ⟨⟨(B.boundaryIndex x y).toNat,by omega⟩,?_⟩
    dsimp only [wallSite]
    rw [Int.toNat_of_nonneg hi.1]
    exact B.boundarySite_index _ _ h
  · rintro ⟨i,hi⟩
    rw [←hi]
    have lt := i.isLt
    exact B.boundarySite_mem _ (by omega) (by omega)

end Trihex.StripTopology.Hexagon
