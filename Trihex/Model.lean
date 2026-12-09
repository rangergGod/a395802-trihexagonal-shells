import Lean

namespace Trihex

abbrev Site := Int × Int

inductive Cell where
  | site (v : Site)
  | up (v : Site)
  | down (v : Site)
  deriving DecidableEq, Repr

def upCorner (a v : Site) : Prop :=
  a = v ∨ a = (v.1 + 1, v.2) ∨ a = (v.1, v.2 + 1)

def downCorner (a v : Site) : Prop :=
  a = (v.1 + 1, v.2 + 1) ∨ a = (v.1 + 1, v.2) ∨ a = (v.1, v.2 + 1)

/-- Edge adjacency of the cells in the infinite trihexagonal tiling. -/
def Adj : Cell → Cell → Prop
  | .site a, .up v | .up v, .site a => upCorner a v
  | .site a, .down v | .down v, .site a => downCorner a v
  | _, _ => False

instance (a b : Cell) : Decidable (Adj a b) := by
  cases a <;> cases b <;> unfold Adj <;> first
    | infer_instance
    | unfold upCorner; infer_instance
    | unfold downCorner; infer_instance

theorem adj_symm {a b : Cell} (h : Adj a b) : Adj b a := by
  cases a <;> cases b <;> exact h

abbrev Region := Cell → Prop

inductive Within (P : Region) (a : Cell) : Cell → Prop where
  | refl (ha : P a) : Within P a a
  | snoc {b c : Cell} (path : Within P a b) (edge : Adj b c) (hc : P c) : Within P a c

namespace Within

theorem start {P : Region} {a b : Cell} (p : Within P a b) : P a := by
  induction p with
  | refl h => exact h
  | snoc _ _ _ ih => exact ih

theorem finish {P : Region} {a b : Cell} (p : Within P a b) : P b := by
  cases p with
  | refl h => exact h
  | snoc _ _ h => exact h

theorem mono {P Q : Region} {a b : Cell} (p : Within P a b)
    (h : ∀ v, P v → Q v) : Within Q a b := by
  induction p with
  | refl ha => exact .refl (h _ ha)
  | snoc _ edge hc ih => exact ih.snoc edge (h _ hc)

theorem trans {P : Region} {a b c : Cell} (p : Within P a b) (q : Within P b c) :
    Within P a c := by
  induction q with
  | refl _ => exact p
  | snoc _ edge hc ih => exact ih.snoc edge hc

theorem reverse {P : Region} {a b : Cell} (p : Within P a b) : Within P b a := by
  induction p with
  | refl ha => exact .refl ha
  | snoc path edge hc ih =>
    exact ((Within.refl hc).snoc (adj_symm edge) path.finish).trans ih

end Within

/-- Concatenate arbitrary many unit steps, in either direction along an integer line. -/
theorem alongInt {P : Region} (f : Int → Cell) (hf : ∀ i, P (f i))
    (step : ∀ i, Within P (f i) (f (i+1))) (x y : Int) : Within P (f x) (f y) := by
  have forward (u : Int) (k : Nat) : Within P (f u) (f (u+(k:Int))) := by
    induction k with
    | zero => simpa using Within.refl (hf u)
    | succ k ih => simpa [Int.natCast_succ,Int.add_assoc] using ih.trans (step (u + (k:Int)))
  by_cases h : x ≤ y
  · have hx := forward x (y-x).toNat
    have eqn : x + ((y-x).toNat : Int) = y := by omega
    rwa [eqn] at hx
  · have hy := forward y (x-y).toNat
    have eqn : y + ((x-y).toNat : Int) = x := by omega
    rw [eqn] at hy
    exact hy.reverse

def Connected (P : Region) : Prop := ∀ a, P a → ∀ b, P b → Within P a b

def Exterior (H S : Region) : Region := fun c => ¬ H c ∧ ¬ S c

structure IsEnclosure (H S : Region) : Prop where
  disjoint : ∀ c, H c → ¬ S c
  hole_connected : Connected H
  shell_connected : Connected S
  surrounds : ∀ x y, H x → Adj x y → ¬ H y → S y
  outside_connected : Connected (Exterior H S)

def regionOf (cs : List Cell) : Region := fun c => c ∈ cs

instance (cs : List Cell) (c : Cell) : Decidable (regionOf cs c) :=
  inferInstanceAs (Decidable (c ∈ cs))

def Feasible (n s : Nat) : Prop :=
  ∃ hs ss : List Cell, hs.Nodup ∧ ss.Nodup ∧ hs.length = n ∧ ss.length = s ∧
    IsEnclosure (regionOf hs) (regionOf ss)

def IsMinimum (n s : Nat) : Prop :=
  Feasible n s ∧ ∀ t, Feasible n t → s ≤ t

theorem minimum_unique {n s t : Nat} (hs : IsMinimum n s) (ht : IsMinimum n t) : s = t :=
  Nat.le_antisymm (hs.2 _ ht.1) (ht.2 _ hs.1)

end Trihex
