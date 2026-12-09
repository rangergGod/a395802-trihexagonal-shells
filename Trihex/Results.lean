import Trihex.Construction
import Trihex.Small
import Trihex.WalkStrip

namespace Trihex

/-- Each new capacity block fits within the interval of swappable boundary faces. -/
theorem capacity_jump {q : Nat} (hq : 7 ≤ q) :
    capacity (q+1) ≤ capacity q + (q+1) := by
  by_cases eq : q=7
  · subst q; decide
  let h := q/2
  have hh : 4 ≤ h := by dsimp [h]; omega
  have pos : h ≤ h*h := by
    have b := Nat.mul_le_mul_right h (show 1 ≤ h by omega)
    simpa using b
  have parity : q=2*h ∨ q=2*h+1 := by dsimp [h]; omega
  rcases parity with he|ho
  · rw [he, capacity_even hh, capacity_odd hh]
    split <;> split <;> omega
  · have sq : (h+1)*(h+1) = h*h+2*h+1 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
    rw [ho, show 2*h+1+1=2*(h+1) by omega,
      capacity_even (show 4 ≤ h+1 by omega), capacity_odd hh, sq]
    split <;> split <;> omega

/-- A finite enclosure with exactly the proposed number of shell cells exists
for every positive hole size. No separation hypothesis is required. -/
theorem feasible_closedValue {n : Nat} (hn : 0<n) : Feasible n (closedValue n) := by
  by_cases small : n ≤ 7
  · exact (formula_through_seven hn small).1
  let p := threshold n
  have edges := threshold_edges hn
  change n ≤ capacity p ∧ capacity (p-1) < n at edges
  have hp : 8 ≤ p := by
    by_cases b : p ≤ 7
    · have le := capacity_mono b
      have c : capacity 7 = 7 := by decide
      omega
    · omega
  obtain ⟨cs,nd,size,spec⟩ := Balanced.filled_enumeration (p := p) (Or.inr hp)
  have jump := capacity_jump (q := p-1) (by omega)
  rw [show p-1+1=p by omega] at jump
  let k := cs.length-n
  have hk : k ≤ p-1 := by dsimp [k]; omega
  have f := (balanced_chain hp).feasible_block cs nd spec k hk
  have hz : cs.length-k=n := by dsimp [k]; omega
  have eqn : 2*(p-1)+1=closedValue n := by change _ = 2*p-1; omega
  rwa [hz,eqn] at f

/-- The short-walk criterion used for hole sizes above seven. -/
def ShortSeparatingWalk : Prop :=
  ∀ (hs ss : List Cell), hs.Nodup → ss.Nodup → 8 ≤ hs.length →
    IsEnclosure (regionOf hs) (regionOf ss) →
    ∃ (o : Site) (ds : List Lower.Direction),
      (Lower.project Lower.dx ds).net=0 ∧ (Lower.project Lower.dy ds).net=0 ∧
      (∀ c ∈ hs, WalkStrip.strictlyInside o ds c) ∧ ds.length ≤ (ss.length+1)/2

/-- Complete formula conditional solely on the explicit short-walk lemma. -/
theorem minimum_of_short_walk (separator : ShortSeparatingWalk) {n : Nat} (hn : 0<n) :
    IsMinimum n (closedValue n) := by
  by_cases small : n ≤ 7
  · exact formula_through_seven hn small
  refine ⟨feasible_closedValue hn, ?_⟩
  intro t realized
  obtain ⟨hs,ss,hd,sd,rfl,rfl,enc⟩ := realized
  obtain ⟨o,ds,hx,hy,inside,bound⟩ := separator hs ss hd sd (by omega) enc
  exact WalkStrip.closedValue_le_of_walk hd hn enc o ds hx hy inside bound

end Trihex
