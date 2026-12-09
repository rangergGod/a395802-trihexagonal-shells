import Trihex.Arithmetic
import Trihex.Lower

/-!
# Balanced extremal strips

The widths in the three axial directions differ by at most one, as do the
two cuts. The resulting square deficit is strictly smaller than twelve.
Together with the exact face and site counts this identifies the rounded
capacity of the strip for every nondegenerate perimeter.
-/

namespace Trihex.Balanced

open Trihex.Lower

structure Strip where
  u : Nat
  v : Nat
  w : Nat
  d : Nat
  e : Nat
  deriving Repr, DecidableEq

/-- Axial widths and diagonal cuts of the balanced strip of perimeter p. -/
def balanced (p : Nat) : Strip :=
  let u := p/3
  let v := (p+1)/3
  let w := (p+2)/3
  let k := u+v-w
  ⟨u, v, w, k/2, (k+1)/2⟩

structure Valid (p : Nat) (s : Strip) : Prop where
  perimeter : s.u+s.v+s.w = p
  cuts : s.d+s.e+s.w = s.u+s.v
  uv : s.u ≤ s.v
  vw : s.v ≤ s.w
  spread : s.w ≤ s.u+1
  positive : 0 < s.d
  de : s.d ≤ s.e
  cutSpread : s.e ≤ s.d+1
  strict : s.e < s.u

theorem balanced_valid {p : Nat} (hp : p = 6 ∨ 8 ≤ p) : Valid p (balanced p) := by
  constructor <;> dsimp [balanced] <;> omega

/-- Actual enumerated interior cells of the strip. -/
def Strip.cells (s : Strip) : Nat :=
  siteRows s.u s.v s.d s.e (s.v-1) + faceRows s.u s.v s.d s.e s.v

private theorem bounded_square (x : Int) (h : -1 ≤ x) (k : x ≤ 1) : x*x ≤ 1 := by
  have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases hx with hx|hx|hx <;> subst x <;> decide

private theorem capacity_cast {p : Nat} (hp : p = 6 ∨ 8 ≤ p) :
    (capacity p : Int) = (p:Int)+1+3*(((p:Int)*p-6*p)/12) := by
  rcases hp with rfl | hp
  · decide
  · rw [capacity_raw hp]
    have hsub : 6*p ≤ p*p := Nat.mul_le_mul_right p (by omega)
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_ediv,
      Int.ofNat_sub hsub, Int.natCast_one]
    rfl

/-- Any strip with these numerical balance and strict cut conditions attains the
    extremal count. Both terms in the count are the finite row enumerations. -/
theorem valid_cells {p : Nat} {s : Strip} (hs : Valid p s) (hp : p = 6 ∨ 8 ≤ p) :
    s.cells = capacity p := by
  obtain ⟨u,v,w,d,e⟩ := s
  rcases hs with ⟨hpw, hc, huv, hvw, hsp, hd, hde, hds, heu⟩
  dsimp only at *
  have hcuts : (d:Int)+e = (u:Int)+v-w := by omega
  have hper : (u:Int)+v+w = (p:Int) := by omega
  have hfaces := count_strip_faces u v d e (by omega) (by omega) (by omega) (by omega)
  have heuler := strip_euler u v d e (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hdef := strip_deficit (u:Int) v w d e hcuts
  have hlo := strip_area_bound (u:Int) v w d e hcuts
  rw [←hfaces,hper] at hdef hlo
  have ha := bounded_square ((u:Int)-v) (by omega) (by omega)
  have hb := bounded_square ((v:Int)-w) (by omega) (by omega)
  have hc' := bounded_square ((w:Int)-u) (by omega) (by omega)
  have hd' := bounded_square ((d:Int)-e) (by omega) (by omega)
  have hhi : (p:Int)*p-6*(faceRows u v d e v : Int) < 12 := by omega
  have hcap := capacity_cast hp
  dsimp only [Strip.cells]
  omega

theorem balanced_cells {p : Nat} (hp : p = 6 ∨ 8 ≤ p) :
    (balanced p).cells = capacity p :=
  valid_cells (balanced_valid hp) hp

end Trihex.Balanced
