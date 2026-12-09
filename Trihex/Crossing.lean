import Trihex.Model

/-! # An exact horizontal-ray intersection test

Coordinates are integers. For tiling queries, the displacement (8,1) on
the scaled grid keeps the test ray away from every lattice vertex. -/

namespace Trihex.Crossing

def center : Cell → Site
  | .site (x,y) => (3*x,3*y)
  | .up (x,y) => (3*x+1,3*y+1)
  | .down (x,y) => (3*x+2,3*y+2)

def scaled (v : Site) : Site := (64*v.1,64*v.2)
def sitePoint (v : Site) : Site := scaled (center (.site v))
def query (c : Cell) : Site := (64*(center c).1+8,64*(center c).2+1)

def right (q a b : Site) : Prop :=
  a.2 < q.2 ∧ q.2 < b.2 ∧ (q.1-a.1)*(b.2-a.2) < (b.1-a.1)*(q.2-a.2)

instance (q a b : Site) : Decidable (right q a b) := by unfold right; infer_instance

def weight (q a b : Site) : Nat := if right q a b ∨ right q b a then 1 else 0

theorem weight_symm (q a b : Site) : weight q a b = weight q b a := by
  simp only [weight,or_comm]

end Trihex.Crossing
