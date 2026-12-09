import Lean

/-!
# The triangular-lattice estimates used in the A395802 lower bound

The coordinate widths below are computed on finite unit-step walks, rather than
supplied as numeric hypotheses. The last section separates the area calculation
from the topological assertion that a shell gives rise to such a walk.
-/

namespace Trihex.Lower

/-- The six unit steps in axial coordinates. -/
inductive Direction where
  | east | north | northWest | west | south | southEast
  deriving Repr, DecidableEq

def dx : Direction → Int
  | .east | .southEast => 1
  | .west | .northWest => -1
  | .north | .south => 0

def dy : Direction → Int
  | .north | .northWest => 1
  | .south | .southEast => -1
  | .east | .west => 0

def dz (s : Direction) : Int := dx s + dy s

/-- Extremes include the start and end of the projected path. -/
structure Profile where
  net : Int
  lo : Int
  hi : Int
  rise : Int
  fall : Int
  deriving Repr, DecidableEq

def project (axis : Direction → Int) : List Direction → Profile
  | [] => ⟨0, 0, 0, 0, 0⟩
  | s :: ss =>
    let t := axis s
    let a := project axis ss
    ⟨t + a.net, min 0 (t + a.lo), max 0 (t + a.hi),
     max 0 t + a.rise, max 0 (-t) + a.fall⟩

def Profile.width (a : Profile) : Int := a.hi - a.lo

/-- Each prefix position lies between the computed extrema. -/
theorem prefix_between (axis : Direction → Int) (xs ys : List Direction) :
    (project axis (xs ++ ys)).lo ≤ (project axis xs).net ∧
    (project axis xs).net ≤ (project axis (xs ++ ys)).hi := by
  induction xs with
  | nil =>
    cases ys <;> simp [project] <;> omega
  | cons s xs ih =>
    simp only [List.cons_append, project] at *
    omega

private theorem profile_invariants (axis : Direction → Int) (ss : List Direction) :
    let a := project axis ss
    a.net = a.rise - a.fall ∧ a.hi ≤ a.rise ∧ -a.lo ≤ a.fall ∧
      a.hi - a.lo ≤ max a.rise a.fall ∧ 0 ≤ a.rise ∧ 0 ≤ a.fall := by
  induction ss with
  | nil => simp [project]
  | cons s ss ih =>
    simp only [project] at *
    omega

private theorem net_z (ss : List Direction) :
    (project dz ss).net = (project dx ss).net + (project dy ss).net := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    simp only [project, dz] at *
    omega

private theorem unit_variation (s : Direction) :
    max 0 (dx s) + max 0 (-(dx s)) + max 0 (dy s) + max 0 (-(dy s)) +
      max 0 (dz s) + max 0 (-(dz s)) = 2 := by
  cases s <;> decide

private theorem total_variation (ss : List Direction) :
    (project dx ss).rise + (project dx ss).fall + (project dy ss).rise +
      (project dy ss).fall + (project dz ss).rise + (project dz ss).fall =
      2 * (ss.length : Int) := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    have h := unit_variation s
    simp only [project, List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

/-- Width bound for a closed lattice walk, measured in its three axial directions. -/
theorem closed_walk_width (ss : List Direction)
    (hx : (project dx ss).net = 0) (hy : (project dy ss).net = 0) :
    (project dx ss).width + (project dy ss).width + (project dz ss).width ≤
      (ss.length : Int) := by
  have hz := net_z ss
  have ax := profile_invariants dx ss
  have ay := profile_invariants dy ss
  have az := profile_invariants dz ss
  have ht := total_variation ss
  unfold Profile.width
  omega

/-- Length bound in all three cases of compressing an alternating tile-center
    cycle. The inputs are the resulting counts; the topological surgery is separate.
    A pair records the number of cycle vertices and the compressed step bound. -/
theorem compression_counts (k s len : Nat)
    (h : (2*k ≤ s ∧ len ≤ k) ∨ (0 < k ∧ 2*k-1 ≤ s ∧ len ≤ k) ∨
         (2*k+1 ≤ s ∧ len ≤ k+1)) :
    len ≤ (s+1)/2 := by omega

/-- Algebraic area deficit of the rectangle with two triangular corners cut off.
    The area unit is one elementary triangular face. -/
theorem strip_deficit (u v w d e : Int) (h : d + e = u + v - w) :
    (u+v+w)*(u+v+w) - 6*(2*u*v-d*d-e*e) =
      2*((u-v)*(u-v)+(v-w)*(v-w)+(w-u)*(w-u)) + 3*((d-e)*(d-e)) := by
  have hw : w = u+v-d-e := by omega
  rw [hw]
  grind

private theorem square_nonneg (t : Int) : 0 ≤ t*t := by
  by_cases ht : 0 ≤ t
  · exact Int.mul_nonneg ht ht
  · have h : t ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem strip_area_bound (u v w d e : Int) (h : d + e = u + v - w) :
    6*(2*u*v-d*d-e*e) ≤ (u+v+w)*(u+v+w) := by
  have hid := strip_deficit u v w d e h
  have h₁ := square_nonneg (u-v)
  have h₂ := square_nonneg (v-w)
  have h₃ := square_nonneg (w-u)
  have h₄ := square_nonneg (d-e)
  omega

/-- Euler's vertex/edge/face relation is enough to force the parity rounding.
    In this lemma T counts faces, i counts interior lattice sites, and n counts cells. -/
theorem rounded_capacity (p T i n : Int)
    (harea : 6*T ≤ p*p) (heuler : 2*i = T-p+2) (hsize : n ≤ i+T) :
    n ≤ p+1+3*((p*p-6*p)/12) := by omega

/-- Fewer than six boundary steps leave no interior lattice vertex; seven leave
    room for at most one. The implication for connected hole sizes is separate. -/
theorem small_interior (p T i : Int) (hp : 3 ≤ p) (hmax : p ≤ 7)
    (harea : 6*T ≤ p*p) (heuler : 2*i = T-p+2) :
    (p ≤ 5 → i ≤ 0) ∧ i ≤ 1 := by
  have hcases : p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
  rcases hcases with h|h|h|h|h <;> subst p <;> omega

/-- Count the x indices in [0, m) that satisfy the given half-open interval.
    This definition visits the individual indices. -/
def intervalCount (l h : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => intervalCount l h m + if l ≤ m ∧ m < h then 1 else 0

theorem intervalCount_eq (l h m : Nat) :
    intervalCount l h m = min m h - min m l := by
  induction m with
  | zero => simp [intervalCount]
  | succ m ih =>
    simp only [intervalCount, ih]
    split <;> omega

/-- Elementary faces counted in row y=j of the clipped rectangle
    0 ≤ x ≤ u, 0 ≤ y ≤ v, d ≤ x+y ≤ u+v-e. An upwards triangle has
    z coordinates x+j, x+j+1; a downwards one has x+j+1, x+j+2. -/
def faceRow (u v d e j : Nat) : Nat :=
  intervalCount (d-j) (u+v-e-j) u +
  intervalCount (d-(j+1)) (u+v-e-(j+1)) u

/-- Explicit finite scan of the first m rows. -/
def faceRows (u v d e : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => faceRows u v d e m + faceRow u v d e m

private theorem descending_squares (a b : Nat) (h : b = a-1) :
    (a:Int)*a - (b:Int)*b = (a:Int)+b := by
  by_cases hzero : a = 0
  · subst a; have : b = 0 := by omega
    subst b; decide
  · have hcast : (a:Int) = (b:Int)+1 := by omega
    rw [hcast]
    grind

private theorem faceRow_eq (u v d e j : Nat)
    (hdu : d ≤ u) (hdv : d ≤ v) (heu : e ≤ u) (hev : e ≤ v) (hj : j < v) :
    (faceRow u v d e j : Int) = 2*(u:Int) -
      ((d-j : Nat):Int) - ((d-(j+1) : Nat):Int) -
      ((e+j-v : Nat):Int) - ((e+(j+1)-v : Nat):Int) := by
  simp only [faceRow, intervalCount_eq, Int.natCast_add]
  omega

private theorem faceRows_prefix (u v d e m : Nat)
    (hdu : d ≤ u) (hdv : d ≤ v) (heu : e ≤ u) (hev : e ≤ v) (hm : m ≤ v) :
    (faceRows u v d e m : Int) = 2*(u:Int)*m - (d:Int)*d +
      ((d-m : Nat):Int)*((d-m : Nat):Int) -
      ((e+m-v : Nat):Int)*((e+m-v : Nat):Int) := by
  induction m with
  | zero =>
    have hv : e-v = 0 := by omega
    simp [faceRows, hv] <;> omega
  | succ j ih =>
    have hj : j < v := by omega
    have hprev := ih (by omega)
    have hr := faceRow_eq u v d e j hdu hdv heu hev hj
    have hl := descending_squares (d-j) (d-(j+1)) (by omega)
    have hh := descending_squares (e+(j+1)-v) (e+j-v) (by omega)
    simp only [faceRows, Int.natCast_add, Int.natCast_one]
    have grow : 2*(u:Int)*((j:Int)+1) = 2*(u:Int)*j + 2*(u:Int) := by grind
    omega

/-- Exact number of elementary faces. Both sides are independently defined:
    the left enumerates integer x/y coordinates and both triangle orientations. -/
theorem count_strip_faces (u v d e : Nat)
    (hdu : d ≤ u) (hdv : d ≤ v) (heu : e ≤ u) (hev : e ≤ v) :
    (faceRows u v d e v : Int) = 2*(u:Int)*v - (d:Int)*d - (e:Int)*e := by
  have h := faceRows_prefix u v d e v hdu hdv heu hev (Nat.le_refl v)
  have hd : d-v = 0 := by omega
  have he : e+v-v = e := by omega
  simpa [hd,he] using h

/-- Strict interior lattice sites in the physical row y=j. Column i represents
    the point (i+1,j), thereby omitting the two vertical boundary lines. -/
def siteRow (u v d e j : Nat) : Nat :=
  intervalCount (d-j) (u+v-e-(j+1)) (u-1)

/-- Explicitly visit physical rows 1, ..., m. -/
def siteRows (u v d e : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => siteRows u v d e m + siteRow u v d e (m+1)

private theorem descending_products (a b : Nat) (h : b = a-1) :
    (a:Int)*((a:Int)-1) - (b:Int)*((b:Int)-1) = 2*(b:Int) ∧
    (a:Int)*((a:Int)+1) - (b:Int)*((b:Int)+1) = 2*(a:Int) := by
  by_cases hzero : a = 0
  · subst a; have : b = 0 := by omega
    subst b; decide
  · have hcast : (a:Int) = (b:Int)+1 := by omega
    rw [hcast]
    constructor <;> grind

private theorem siteRow_eq (u v d e j : Nat)
    (hu : 0 < u) (hdu : d ≤ u) (heu : e ≤ u)
    (hwidth : d+e < u+v) (hj₀ : 0 < j) (hj : j < v) :
    (siteRow u v d e j : Int) = (u:Int)-1 -
      ((d-j : Nat):Int) - ((e+j-v : Nat):Int) := by
  simp only [siteRow, intervalCount_eq]
  omega

private theorem siteRows_prefix (u v d e m : Nat)
    (hu : 0 < u) (hdu : d ≤ u) (hdv : d ≤ v) (heu : e ≤ u) (hev : e ≤ v)
    (hwidth : d+e < u+v) (hm : m < v) :
    2*(siteRows u v d e m : Int) = 2*((u:Int)-1)*m - (d:Int)*((d:Int)-1) +
      ((d-m : Nat):Int)*(((d-m : Nat):Int)-1) -
      ((e+m-v : Nat):Int)*(((e+m-v : Nat):Int)+1) := by
  induction m with
  | zero =>
    have hv : e-v = 0 := by omega
    simp [siteRows, hv] <;> omega
  | succ j ih =>
    have hprev := ih (by omega)
    have hr := siteRow_eq u v d e (j+1) hu hdu heu hwidth (by omega) hm
    have hl := (descending_products (d-j) (d-(j+1)) (by omega)).1
    have hh := (descending_products (e+(j+1)-v) (e+j-v) (by omega)).2
    simp only [siteRows, Int.natCast_add, Int.natCast_one]
    have grow : 2*((u:Int)-1)*((j:Int)+1) = 2*((u:Int)-1)*j + 2*((u:Int)-1) := by grind
    omega

/-- Twice the exact number of strict interior grid vertices in a strip polygon. -/
theorem count_strip_sites (u v d e : Nat)
    (hu : 0 < u) (hv : 0 < v) (hdu : d ≤ u) (hdv : d ≤ v) (heu : e ≤ u) (hev : e ≤ v)
    (hwidth : d+e < u+v) :
    2*(siteRows u v d e (v-1) : Int) =
      2*((u:Int)-1)*((v:Int)-1) - (d:Int)*((d:Int)-1) - (e:Int)*((e:Int)-1) := by
  have h := siteRows_prefix u v d e (v-1) hu hdu hdv heu hev hwidth (by omega)
  have h₁ : d-(v-1) = 0 ∨ d-(v-1) = 1 := by omega
  have h₂ : e+(v-1)-v = e-1 := by omega
  have h₃ : ((v-1 : Nat):Int) = (v:Int)-1 := by omega
  have corner : ((e-1 : Nat):Int)*(((e-1 : Nat):Int)+1) = (e:Int)*((e:Int)-1) := by
    by_cases he : e = 0
    · subst e; decide
    · have he₁ : ((e-1 : Nat):Int) = (e:Int)-1 := by omega
      rw [he₁]; grind
  rw [h₂,h₃,corner] at h
  rcases h₁ with h₁|h₁ <;> rw [h₁] at h <;> simp at h <;> omega

/-- Pick/Euler identity derived from face and vertex enumeration, not assumed. -/
theorem strip_euler (u v d e : Nat)
    (hu : 0 < u) (hv : 0 < v) (hdu : d ≤ u) (hdv : d ≤ v) (heu : e ≤ u) (hev : e ≤ v)
    (hwidth : d+e < u+v) :
    2*(siteRows u v d e (v-1) : Int) = (faceRows u v d e v : Int) -
      (2*(u:Int)+2*(v:Int)-(d:Int)-(e:Int)) + 2 := by
  rw [count_strip_sites u v d e hu hv hdu hdv heu hev hwidth,
      count_strip_faces u v d e hdu hdv heu hev]
  grind

/-- Rounded upper bound on the total cells of an explicitly scanned strip.
    The only geometric assumptions on its shape are the nondegeneracy and cut bounds. -/
theorem count_strip_capacity (u v d e : Nat)
    (hu : 0 < u) (hv : 0 < v) (hdu : d ≤ u) (hdv : d ≤ v) (heu : e ≤ u) (hev : e ≤ v)
    (hwidth : d+e < u+v) :
    let p := 2*(u:Int)+2*(v:Int)-(d:Int)-(e:Int)
    (siteRows u v d e (v-1) : Int) + (faceRows u v d e v : Int) ≤
      p+1+3*((p*p-6*p)/12) := by
  dsimp only
  apply rounded_capacity _ (faceRows u v d e v) (siteRows u v d e (v-1)) _
  · rw [count_strip_faces u v d e hdu hdv heu hev]
    have h := strip_area_bound (u:Int) (v:Int) ((u:Int)+v-d-e) (d:Int) (e:Int) (by omega)
    have hi : (u:Int)+v+((u:Int)+v-d-e) = 2*(u:Int)+2*(v:Int)-d-e := by omega
    rwa [hi] at h
  · exact strip_euler u v d e hu hv hdu hdv heu hev hwidth
  · omega

end Trihex.Lower

