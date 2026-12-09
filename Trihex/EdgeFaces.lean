import Trihex.Boundary

/-! # The two triangular faces on an oriented axial boundary edge -/

namespace Trihex.StripTopology.Hexagon

inductive Heading where
  | east | north | northWest | west | south | southEast

def Heading.step : Heading → Site → Site
  | .east, (x,y) => (x+1,y)
  | .north, (x,y) => (x,y+1)
  | .northWest, (x,y) => (x-1,y+1)
  | .west, (x,y) => (x-1,y)
  | .south, (x,y) => (x,y-1)
  | .southEast, (x,y) => (x+1,y-1)

structure EdgeFaces where
  inside : Cell
  outside : Cell
  innerTip : Site
  outerTip : Site

def Heading.bridges : Heading → Site → EdgeFaces
  | .east, (x,y) =>
    ⟨.up (x,y), .down (x,y-1), (x,y+1), (x+1,y-1)⟩
  | .north, (x,y) =>
    ⟨.down (x-1,y), .up (x,y), (x-1,y+1), (x+1,y)⟩
  | .northWest, (x,y) =>
    ⟨.up (x-1,y), .down (x-1,y), (x-1,y), (x,y+1)⟩
  | .west, (x,y) =>
    ⟨.down (x-1,y-1), .up (x-1,y), (x,y-1), (x-1,y+1)⟩
  | .south, (x,y) =>
    ⟨.up (x,y-1), .down (x-1,y-1), (x+1,y-1), (x-1,y)⟩
  | .southEast, (x,y) =>
    ⟨.down (x,y-1), .up (x,y-1), (x+1,y), (x,y-1)⟩

theorem Heading.face_incidence (t : Heading) (v : Site) :
    (∀ c, Adj (t.bridges v).inside c ↔
      c = .site v ∨ c = .site (t.step v) ∨ c = .site (t.bridges v).innerTip) ∧
    (∀ c, Adj (t.bridges v).outside c ↔
      c = .site v ∨ c = .site (t.step v) ∨ c = .site (t.bridges v).outerTip) := by
  obtain ⟨x,y⟩ := v
  constructor <;> intro c <;> cases t <;> cases c <;>
    simp [Heading.bridges,Heading.step,Adj,upCorner,downCorner] <;> grind

variable (B : Hexagon)

def headingAt (i : Int) : Heading :=
  if i < B.c₁ then .east
  else if i < B.c₂ then .north
  else if i < B.c₃ then .northWest
  else if i < B.c₄ then .west
  else if i < B.c₅ then .south
  else .southEast

def bridgesAt (i : Int) : EdgeFaces := (B.headingAt i).bridges (B.boundarySite i)

set_option maxHeartbeats 2000000

theorem boundary_step (i : Int) (hi : 0 ≤ i) (hp : i < B.perimeter) :
    (B.headingAt i).step (B.boundarySite i) = B.boundarySite (B.boundaryNext i) := by
  have prop := B.proper
  unfold boundaryNext
  split <;> unfold boundarySite headingAt
  all_goals repeat' split
  all_goals apply Prod.ext <;>
    simp only [Heading.step,c₁,c₂,c₃,c₄,c₅,perimeter] at * <;> omega

structure EdgeFacts (B : Hexagon) (start finish : Site) (f : EdgeFaces) : Prop where
  inside_neighbors : ∀ c, Adj f.inside c ↔ c = .site start ∨ c = .site finish ∨ c = .site f.innerTip
  outside_neighbors : ∀ c, Adj f.outside c ↔ c = .site start ∨ c = .site finish ∨ c = .site f.outerTip
  tip_inside : B.strict f.innerTip.1 f.innerTip.2
  tip_outside : ¬ B.closed f.outerTip.1 f.outerTip.2
  inside_filled : B.filled f.inside
  inside_peripheral : ¬ B.insideCore f.inside
  outside_unbounded : B.unbounded f.outside
  outside_peripheral : ¬ B.far f.outside

theorem bridgesAt_spec (i : Int) (hi : 0 ≤ i) (hp : i < B.perimeter) :
    EdgeFacts B (B.boundarySite i) (B.boundarySite (B.boundaryNext i)) (B.bridgesAt i) := by
  have h := (B.headingAt i).face_incidence (B.boundarySite i)
  rw [B.boundary_step i hi hp] at h
  refine ⟨h.1,h.2,?_,?_,?_,?_,?_,?_⟩
  all_goals
    have proper := B.proper
    unfold bridgesAt headingAt boundarySite
    repeat' split
    all_goals simp only [Heading.bridges,strict,closed,filled,insideCore,unbounded,far,two,
      c₁,c₂,c₃,c₄,c₅,perimeter] at * <;> omega

theorem EdgeFacts.inside_boundary_neighbors {B : Hexagon} {start finish v : Site} {f : EdgeFaces}
    (facts : EdgeFacts B start finish f) (hv : B.onBoundary v) :
    Adj f.inside (.site v) ↔ v = start ∨ v = finish := by
  rw [facts.inside_neighbors]
  simp only [Cell.site.injEq]
  have ne : v ≠ f.innerTip := by rintro rfl; exact hv.2 facts.tip_inside
  grind

theorem EdgeFacts.outside_boundary_neighbors {B : Hexagon} {start finish v : Site} {f : EdgeFaces}
    (facts : EdgeFacts B start finish f) (hv : B.onBoundary v) :
    Adj f.outside (.site v) ↔ v = start ∨ v = finish := by
  rw [facts.outside_neighbors]
  simp only [Cell.site.injEq]
  have ne : v ≠ f.outerTip := by rintro rfl; exact facts.tip_outside hv.1
  grind

end Trihex.StripTopology.Hexagon
