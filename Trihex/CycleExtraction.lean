import Lean

/-!
# Odd simple cycles inside finite closed walks

An edge may carry any natural weight, for example zero or one according
to whether it crosses a fixed ray. Deleting a repeated-vertex segment
splits the walk into two closed walks whose weights add to the original.
This argument does not require graph symmetry, a planar embedding, or a
choice of crossing function.
-/

namespace Trihex.CycleExtraction

variable {α : Type}

/-- The list records successive edge sources. The final edge ends at z. -/
def Valid (edge : α → α → Prop) : List α → α → Prop
  | [], _ => True
  | a::xs, z => edge a (xs.headD z) ∧ Valid edge xs z

/-- Sum the weights of all edges, including the final edge leading to z. -/
def weight (w : α → α → Nat) : List α → α → Nat
  | [], _ => 0
  | a::xs, z => w a (xs.headD z) + weight w xs z

private theorem head_append (xs ys : List α) (z : α) :
    (xs++ys).headD z = xs.headD (ys.headD z) := by
  cases xs <;> rfl

theorem valid_append (E : α → α → Prop) (xs ys : List α) (z : α) :
    Valid E (xs++ys) z ↔ Valid E xs (ys.headD z) ∧ Valid E ys z := by
  induction xs with
  | nil => simp [Valid]
  | cons x xs ih => simp only [List.cons_append, Valid, head_append, ih, and_assoc]

theorem weight_append (w : α → α → Nat) (xs ys : List α) (z : α) :
    weight w (xs++ys) z = weight w xs (ys.headD z) + weight w ys z := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => simp only [List.cons_append, weight, head_append, ih, Nat.add_assoc]

private theorem split_duplicate (xs : List α) (h : ¬xs.Nodup) :
    ∃ v pre mid post, xs = pre ++ ((v::mid) ++ (v::post)) := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · obtain ⟨mid,post,hx⟩ := List.append_of_mem ha
      exact ⟨a,[],mid,post,by simp [hx]⟩
    · have hxs : ¬xs.Nodup := fun hn => h (List.nodup_cons.mpr ⟨ha,hn⟩)
      obtain ⟨v,pre,mid,post,hx⟩ := ih hxs
      exact ⟨v,a::pre,mid,post,by rw [hx]; rfl⟩

/-- A simple, closed, odd-weight cycle written once around, without repeating
    its first vertex at the end of the source list. -/
structure OddCycle (E : α → α → Prop) (w : α → α → Nat) (xs : List α) (z : α) : Prop where
  nonempty : xs ≠ []
  closed : xs.headD z = z
  edges : Valid E xs z
  odd : weight w xs z % 2 = 1
  simple : xs.Nodup

private theorem extract_bounded (E : α → α → Prop) (w : α → α → Nat)
    (allowed : List α) (n : Nat) (xs : List α) (z : α)
    (hlen : xs.length ≤ n) (sub : xs ⊆ allowed)
    (closed : xs.headD z = z) (path : Valid E xs z) (parity : weight w xs z % 2 = 1) :
    ∃ ys b, OddCycle E w ys b ∧ ys ⊆ allowed := by
  induction n generalizing xs z with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hx,weight] at parity
  | succ n ih =>
    by_cases simple : xs.Nodup
    · have hn : xs ≠ [] := by rintro rfl; simp [weight] at parity
      exact ⟨xs,z,⟨hn,closed,path,parity,simple⟩,sub⟩
    · obtain ⟨v,pre,mid,post,rfl⟩ := split_duplicate xs simple
      simp only [head_append,List.headD_cons] at closed
      simp only [valid_append,head_append,List.headD_cons] at path
      simp only [weight_append,head_append,List.headD_cons] at parity
      simp only [List.length_append,List.length_cons] at hlen
      by_cases odd : weight w (v::mid) v % 2 = 1
      · apply ih (v::mid) v (by simp; omega) _ rfl path.2.1 odd
        intro a ha
        exact sub (List.mem_append_right _ (List.mem_append_left _ ha))
      · apply ih (pre ++ v::post) z (by simp; omega) _ _ _ _
        · intro a ha
          rcases List.mem_append.mp ha with h|h
          · exact sub (List.mem_append_left _ h)
          · exact sub (List.mem_append_right _ (List.mem_append_right _ h))
        · simpa only [head_append,List.headD_cons] using closed
        · exact (valid_append ..).2 ⟨path.1,path.2.2⟩
        · rw [weight_append]
          simp only [List.headD_cons]
          omega

/-- A closed walk of odd weight contains an odd simple cycle on its vertices. -/
theorem extract_odd_cycle (E : α → α → Prop) (w : α → α → Nat)
    (xs : List α) (z : α) (closed : xs.headD z = z)
    (path : Valid E xs z) (parity : weight w xs z % 2 = 1) :
    ∃ ys b, OddCycle E w ys b ∧ ys ⊆ xs :=
  extract_bounded E w xs xs.length xs z (Nat.le_refl _) (fun {_} h => h) closed path parity

/-- The bound allows the input list to revisit vertices arbitrarily many times. -/
theorem extract_odd_cycle_length (E : α → α → Prop) (w : α → α → Nat)
    (xs allowed : List α) (z : α) (sub : xs ⊆ allowed) (closed : xs.headD z = z)
    (path : Valid E xs z) (parity : weight w xs z % 2 = 1) :
    ∃ ys b, OddCycle E w ys b ∧ ys ⊆ xs ∧ ys.length ≤ allowed.length := by
  obtain ⟨ys,b,hys,hsub⟩ := extract_odd_cycle E w xs z closed path parity
  refine ⟨ys,b,hys,hsub,?_⟩
  have below : ys ⊆ allowed := fun {_} h => sub (hsub h)
  have distinct := hys.simple
  clear hys hsub sub
  classical
  induction ys generalizing allowed with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨ha,hy⟩ := List.nodup_cons.mp distinct
    have mem : a∈allowed := below (by simp)
    have sub' : ys ⊆ allowed.erase a := by
      intro x hx
      have hne : x ≠ a := fun he => ha (he ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (below (List.mem_cons_of_mem _ hx))
    have shrink := ih _ sub' hy
    rw [List.length_erase_of_mem mem] at shrink
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

end Trihex.CycleExtraction
