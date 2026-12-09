import Lean

/-!
# The integer capacities and their inverse

This file proves integer identities. Applying its capacity to the tiling
requires a geometric upper bound on hole size and an attaining construction.
-/

namespace Trihex

private def evenCapacity (h : Nat) : Nat :=
  h * h - h + (if h % 3 = 0 then 1 else 0)

private def oddCapacity (h : Nat) : Nat :=
  h * h - (if h % 3 = 1 then 0 else 1)

/-- Sharp hole capacity at shell budget `2*p-1`.  At p < 3 the budget
cannot enclose even one cell. -/
def capacity (p : Nat) : Nat :=
  if p < 3 then 0 else if p ≤ 5 then 1 else if p ≤ 7 then 7
  else if p % 2 = 0 then evenCapacity (p / 2) else oddCapacity (p / 2)

private theorem sq_succ (k : Nat) :
    (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private theorem sq_linear (a k b : Nat) :
    (a*k+b)*(a*k+b) = (a*a)*(k*k) + ((a*b)*k + (a*b)*k) + b*b := by
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

private theorem le_sq (k : Nat) : k ≤ k*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change k+1 ≤ (k+1)*(k+1)
    rw [sq_succ]
    omega

theorem capacity_even {h : Nat} (hh : 4 ≤ h) :
    capacity (2*h) = h*h-h + (if h % 3 = 0 then 1 else 0) := by
  have h₁ : ¬ 2*h < 3 := by omega
  have h₂ : ¬ 2*h ≤ 5 := by omega
  have h₃ : ¬ 2*h ≤ 7 := by omega
  have h₄ : (2*h) % 2 = 0 := by omega
  have h₅ : (2*h) / 2 = h := by omega
  simp only [capacity, h₁, h₂, h₃, if_false, h₄, if_true, h₅, evenCapacity]

theorem capacity_odd {h : Nat} (hh : 4 ≤ h) :
    capacity (2*h+1) = h*h - (if h % 3 = 1 then 0 else 1) := by
  have h₁ : ¬ 2*h+1 < 3 := by omega
  have h₂ : ¬ 2*h+1 ≤ 5 := by omega
  have h₃ : ¬ 2*h+1 ≤ 7 := by omega
  have h₄ : ¬ (2*h+1) % 2 = 0 := by omega
  have h₅ : (2*h+1) / 2 = h := by omega
  simp only [capacity, h₁, h₂, h₃, if_false, h₄, h₅, oddCapacity]

private theorem capacity_raw_aux (k r : Nat) (hr : r < 6) (hp : 8 ≤ 6*k+r) :
    capacity (6*k+r) = 6*k+r+1 + 3*(((6*k+r)*(6*k+r)-6*(6*k+r))/12) := by
  have h₁ : ¬6*k+r < 3 := by omega
  have h₂ : ¬6*k+r ≤ 5 := by omega
  have h₃ : ¬6*k+r ≤ 7 := by omega
  have hdiv : (6*k+r)/2 = 3*k+r/2 := by omega
  have hsq := le_sq k
  simp only [capacity, h₁, h₂, h₃, if_false, hdiv, evenCapacity, oddCapacity, sq_linear]
  have hr' : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases hr' with h|h|h|h|h|h <;> subst r <;> simp <;> split <;> omega

/-- The geometric integer-area formula for the capacity after the exceptional small cases. -/
theorem capacity_raw {p : Nat} (hp : 8 ≤ p) :
    capacity p = p+1 + 3*((p*p-6*p)/12) := by
  have he : 6*(p/6)+p%6 = p := by omega
  have h := capacity_raw_aux (p/6) (p%6) (by omega) (by omega)
  simpa only [he] using h

private theorem capacity_step (p : Nat) : capacity p ≤ capacity (p+1) := by
  by_cases hp : p < 8
  · have z : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
    rcases z with h|h|h|h|h|h|h|h <;> subst p <;> decide
  · let h := p / 2
    have hh : 4 ≤ h := by dsimp [h]; omega
    have hhs : 4 ≤ h+1 := by omega
    have hp' : p=2*h ∨ p=2*h+1 := by dsimp [h]; omega
    have hsq := le_sq h
    rcases hp' with he|ho
    · rw [he, capacity_even hh, capacity_odd hh]
      split <;> split <;> omega
    · rw [ho, show 2*h+1+1=2*(h+1) by omega,
          capacity_odd hh, capacity_even hhs, sq_succ]
      split <;> split <;> omega

theorem capacity_mono {p q : Nat} (h : p ≤ q) : capacity p ≤ capacity q := by
  induction q with
  | zero =>
    have hp : p=0 := by omega
    subst p
    exact Nat.le_refl _
  | succ q ih =>
    by_cases hp : p ≤ q
    · exact Nat.le_trans (ih hp) (capacity_step q)
    · have h' : p=q+1 := by omega
      rw [h']
      exact Nat.le_refl _

/-- Integer square root by reduction to one fourth of the input. -/
def floorSqrt (n : Nat) : Nat :=
  if n = 0 then 0 else
    let t := 2 * floorSqrt (n/4)
    if (t+1)*(t+1) ≤ n then t+1 else t
termination_by n
decreasing_by omega

theorem floorSqrt_spec (n : Nat) :
    floorSqrt n * floorSqrt n ≤ n ∧ n < (floorSqrt n + 1) * (floorSqrt n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n=0
    · subst n
      rw [floorSqrt]
      decide
    · let k := floorSqrt (n/4)
      have hi := ih (n/4) (by omega)
      change k*k ≤ n/4 ∧ n/4 < (k+1)*(k+1) at hi
      rw [sq_succ] at hi
      have s₀ : (2*k)*(2*k) = 4*(k*k) := by
        calc (2*k)*(2*k) = (2*2)*(k*k) := by ac_rfl
             _ = 4*(k*k) := by rfl
      have s₂ : (2*k+2)*(2*k+2) = 4*(k*k)+8*k+4 := by
        rw [sq_linear]
        omega
      have lo : (2*k)*(2*k) ≤ n := by omega
      have up : n < (2*k+2)*(2*k+2) := by omega
      have rewriteRoot : floorSqrt n =
          if (2*k+1)*(2*k+1) ≤ n then 2*k+1 else 2*k := by
        rw [floorSqrt]; simp only [hz, if_false]; rfl
      rw [rewriteRoot]
      by_cases hc : (2*k+1)*(2*k+1) ≤ n
      · simp only [hc, if_true]
        exact ⟨True.intro, up⟩
      · simp only [hc, if_false]
        exact ⟨lo, by omega⟩

theorem floorSqrt_eq_of_bounds {n k : Nat}
    (lo : k*k ≤ n) (hi : n < (k+1)*(k+1)) : floorSqrt n = k := by
  have spec := floorSqrt_spec n
  by_cases h : k < floorSqrt n
  · have h' : k+1 ≤ floorSqrt n := by omega
    have := Nat.mul_le_mul h' h'
    omega
  · by_cases h' : floorSqrt n < k
    · have h'' : floorSqrt n+1 ≤ k := by omega
      have := Nat.mul_le_mul h'' h''
      omega
    · omega

/-- The first perimeter parameter whose capacity reaches the required hole size. -/
def thresholdBlock (k r : Nat) : Nat :=
  if r=0 ∧ k % 3 = 1 then 2*k+1
  else if k + (if k % 3 = 2 then 1 else 0) < r then 2*k+3 else 2*k+2

def threshold (n : Nat) : Nat :=
  if n=0 then 0 else if n=1 then 3 else if n≤7 then 6 else if n=8 then 8
  else let k := floorSqrt n; thresholdBlock k (n-k*k)

/-- The proposed minimum, explicitly computable in terms of an integer square root. -/
def closedValue (n : Nat) : Nat := 2 * threshold n - 1

private theorem block_edges {k r : Nat} (hk : 4 ≤ k) (hr : r ≤ 2*k) :
    k*k+r ≤ capacity (thresholdBlock k r) ∧
    capacity (thresholdBlock k r - 1) < k*k+r := by
  have hks : 4 ≤ k+1 := by omega
  have hsq := le_sq k
  have hA : capacity (2*k) < k*k := by
    rw [capacity_even hk]; split <;> omega
  have hB : k*k+r ≤ capacity (2*k+1) ↔ r=0 ∧ k%3=1 := by
    rw [capacity_odd hk]; split <;> omega
  have hC : k*k+r ≤ capacity (2*k+2) ↔ r ≤ k + (if k%3=2 then 1 else 0) := by
    rw [show 2*k+2=2*(k+1) by omega, capacity_even hks, sq_succ]
    split <;> split <;> omega
  have hD : k*k+r ≤ capacity (2*k+3) := by
    rw [show 2*k+3=2*(k+1)+1 by omega, capacity_odd hks, sq_succ]
    split <;> omega
  by_cases hfirst : r=0 ∧ k % 3 = 1
  · rw [thresholdBlock, if_pos hfirst, show 2*k+1-1=2*k by omega]
    omega
  · by_cases hlate : k + (if k%3=2 then 1 else 0) < r
    · rw [thresholdBlock, if_neg hfirst, if_pos hlate, show 2*k+3-1=2*k+2 by omega]
      omega
    · rw [thresholdBlock, if_neg hfirst, if_neg hlate, show 2*k+2-1=2*k+1 by omega]
      omega

theorem threshold_edges {n : Nat} (hn : 0 < n) :
    n ≤ capacity (threshold n) ∧ capacity (threshold n - 1) < n := by
  by_cases hs : n < 16
  · by_cases h8 : n ≤ 8
    · have z : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
      rcases z with h|h|h|h|h|h|h|h <;> subst n <;> decide
    · have three : floorSqrt n = 3 := floorSqrt_eq_of_bounds (by omega) (by omega)
      have z : n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 := by omega
      rcases z with h|h|h|h|h|h|h <;> subst n <;>
        simp [threshold, three, thresholdBlock, capacity, evenCapacity, oddCapacity]
  · let k := floorSqrt n
    let r := n-k*k
    have hh := floorSqrt_spec n
    change k*k ≤ n ∧ n < (k+1)*(k+1) at hh
    rw [sq_succ] at hh
    have hk : 4 ≤ k := by
      apply Classical.byContradiction
      intro h
      have z : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
      rcases z with h'|h'|h'|h' <;> rw [h'] at hh <;> omega
    have hr : r ≤ 2*k := by dsimp [r]; omega
    have hx := block_edges hk hr
    have hn' : k*k+r=n := by dsimp [r]; omega
    rw [hn'] at hx
    have hn0 : ¬ n=0 := by omega
    have hn1 : ¬ n=1 := by omega
    have hn7 : ¬ n≤7 := by omega
    have hn8 : ¬ n=8 := by omega
    simpa only [threshold, hn0, hn1, hn7, hn8, if_false] using hx

/-- The fully quantified inversion. It also excludes all smaller parameters. -/
theorem threshold_spec {n p : Nat} (hn : 0 < n) :
    n ≤ capacity p ↔ threshold n ≤ p := by
  have he := threshold_edges hn
  constructor
  · intro hp
    apply Classical.byContradiction
    intro h
    have hle : p ≤ threshold n - 1 := by omega
    have := capacity_mono hle
    omega
  · intro h
    exact Nat.le_trans he.1 (capacity_mono h)

/-- An exact conversion from a geometric shell budget to the numerical closed form. -/
theorem capacity_budget_iff {n s : Nat} (hn : 0 < n) :
    n ≤ capacity ((s+1)/2) ↔ closedValue n ≤ s := by
  rw [threshold_spec hn]
  unfold closedValue
  omega

theorem closedValue_block {k r : Nat} (hn : 9 ≤ k*k+r) (hr : r ≤ 2*k) :
    closedValue (k*k+r) =
      if r=0 ∧ k%3=1 then 4*k+1
      else if k+(if k%3=2 then 1 else 0)<r then 4*k+5 else 4*k+3 := by
  have h₀ : ¬k*k+r=0 := by omega
  have h₁ : ¬k*k+r=1 := by omega
  have h₇ : ¬k*k+r≤7 := by omega
  have h₈ : ¬k*k+r=8 := by omega
  have hroot : floorSqrt (k*k+r)=k :=
    floorSqrt_eq_of_bounds (by omega) (by rw [sq_succ]; omega)
  simp only [closedValue, threshold, h₀, h₁, h₇, h₈, if_false, hroot,
    show k*k+r-k*k=r by omega, thresholdBlock]
  by_cases hfirst : r=0 ∧ k%3=1
  · simp only [if_pos hfirst]; omega
  · by_cases hlast : k+(if k%3=2 then 1 else 0)<r
    · simp only [hfirst, hlast, if_false, if_true]; omega
    · simp only [hfirst, hlast, if_false]; omega

def ceilSqrt (n : Nat) : Nat :=
  let k := floorSqrt n
  if k*k = n then k else k+1

/-- The ceiling operation used below really is the least natural with square ≥ n. -/
theorem ceilSqrt_spec (n t : Nat) : ceilSqrt n ≤ t ↔ n ≤ t*t := by
  let k := floorSqrt n
  have hs := floorSqrt_spec n
  change k*k ≤ n ∧ n < (k+1)*(k+1) at hs
  change (if k*k=n then k else k+1) ≤ t ↔ n ≤ t*t
  by_cases h : k*k=n
  · rw [if_pos h]
    constructor
    · intro ht
      have := Nat.mul_le_mul ht ht
      omega
    · intro ht
      by_cases htk : t < k
      · have he : t+1 ≤ k := by omega
        have := Nat.mul_le_mul he he
        rw [sq_succ] at this
        omega
      · omega
  · rw [if_neg h]
    constructor
    · intro ht
      have := Nat.mul_le_mul ht ht
      omega
    · intro ht
      by_cases htk : t ≤ k
      · have := Nat.mul_le_mul htk htk
        omega
      · omega

private theorem ceilSqrt_four_block {k r : Nat} (hr : r ≤ 2*k) :
    ceilSqrt (4*(k*k+r)) =
      if r=0 then 2*k else if r ≤ k then 2*k+1 else 2*k+2 := by
  have s₀ : (2*k)*(2*k) = 4*(k*k) := by
    calc (2*k)*(2*k) = (2*2)*(k*k) := by ac_rfl
         _ = 4*(k*k) := by rfl
  have s₁ : (2*k+1)*(2*k+1) = 4*(k*k)+4*k+1 := by rw [sq_succ, s₀]; omega
  have s₂ : (2*k+2)*(2*k+2) = 4*(k*k)+8*k+4 := by rw [sq_linear]; omega
  by_cases h : r ≤ k
  · have hf : floorSqrt (4*(k*k+r)) = 2*k := floorSqrt_eq_of_bounds (by omega) (by omega)
    unfold ceilSqrt
    rw [hf]
    by_cases hz : r=0
    · simp only [hz, if_true]; rw [if_pos (by omega)]
    · simp only [hz, h, if_false, if_true]; rw [if_neg (by omega)]
  · have hf : floorSqrt (4*(k*k+r)) = 2*k+1 :=
      floorSqrt_eq_of_bounds (by omega) (by change 4*(k*k+r) < (2*k+2)*(2*k+2); omega)
    have hz : r≠0 := by omega
    simp only [ceilSqrt, hf, h, hz, if_false, if_neg (show (2*k+1)*(2*k+1) ≠ 4*(k*k+r) by omega)]

/-- The two Boolean tests make the alternative correction formula executable. -/
def squareCorrection (n : Nat) : Bool :=
  let k := floorSqrt n
  decide (k*k=n ∧ k%3 ≠ 1)

def hexCorrection (n : Nat) : Bool :=
  let k := floorSqrt n
  decide (n=k*k+k+1 ∧ k%3=2)

theorem squareCorrection_iff (n : Nat) :
    squareCorrection n = true ↔ ∃ t : Nat, n=t*t ∧ (t%3=0 ∨ t%3=2) := by
  simp only [squareCorrection, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨floorSqrt n, h.1.symm, by omega⟩
  · rintro ⟨t, he, hm⟩
    subst n
    have hroot : floorSqrt (t*t) = t :=
      floorSqrt_eq_of_bounds (Nat.le_refl _) (by rw [sq_succ]; omega)
    rw [hroot]
    omega

private theorem hex_parameter (q : Nat) :
     9*((q+1)*(q+1))-3*(q+1)+1 = (3*q+2)*(3*q+2)+(3*q+2)+1 := by
  rw [sq_succ, sq_linear]; omega

theorem hexCorrection_iff (n : Nat) :
    hexCorrection n = true ↔ ∃ j : Nat, 1 ≤ j ∧ n = 9*(j*j)-3*j+1 := by
  simp only [hexCorrection, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hm⟩
    let k := floorSqrt n
    change n=k*k+k+1 at h
    change k%3=2 at hm
    refine ⟨k/3+1, by omega, ?_⟩
    rw [hex_parameter, show 3*(k/3)+2=k by omega]
    exact h
  · rintro ⟨j, hj, he⟩
    cases j with
    | zero => omega
    | succ q =>
      rw [hex_parameter] at he
      let k := 3*q+2
      change n=k*k+k+1 at he
      have hk : 2 ≤ k := by dsimp [k]; omega
      have hf : floorSqrt n = k := floorSqrt_eq_of_bounds (by omega) (by rw [sq_succ]; omega)
      rw [hf]
      exact ⟨he, by dsimp [k]; omega⟩

/-- Alternative all-n formula (n ≥ 9) with the +2 square and -2 hexagonal corrections.
The predicates are characterized by the preceding two iff theorems. -/
theorem closedValue_rare {n : Nat} (hn : 9 ≤ n) :
    closedValue n = 2*ceilSqrt (4*n)+1 +
      (if squareCorrection n then 2 else 0) - (if hexCorrection n then 2 else 0) := by
  let k := floorSqrt n
  let r := n-k*k
  have hs := floorSqrt_spec n
  change k*k≤n ∧ n<(k+1)*(k+1) at hs
  rw [sq_succ] at hs
  have he : k*k+r=n := by dsimp [r]; omega
  have hr : r≤2*k := by dsimp [r]; omega
  have val := closedValue_block (k := k) (r := r) (by omega) hr
  rw [he] at val
  have ce := ceilSqrt_four_block hr
  rw [he] at ce
  rw [val, ce]
  simp only [squareCorrection, hexCorrection, decide_eq_true_eq]
  change _ = 2 * _ + 1 + (if k*k=n ∧ k%3≠1 then 2 else 0) -
    (if n=k*k+k+1 ∧ k%3=2 then 2 else 0)
  clear val ce
  repeat' first | omega | split

end Trihex

