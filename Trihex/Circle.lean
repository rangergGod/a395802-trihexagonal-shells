import Trihex.Upper

/-! A connected vertex cover of a cycle of length n has at least n-1 labels.
    Repetitions in the input list are permitted. -/

namespace Trihex.Circle

variable {n : Nat}

def succ (i : Fin n) : Fin n := ⟨if i.val+1<n then i.val+1 else 0, by split <;> have := i.isLt <;> omega⟩

def Near (a b : Fin n) : Prop := a=b ∨ succ a=b ∨ succ b=a

instance (a b : Fin n) : Decidable (Near a b) := by
  unfold Near
  infer_instance

inductive Walk (p : Fin n → Prop) (a : Fin n) : Fin n → Prop where
  | refl (ha : p a) : Walk p a a
  | snoc {b c : Fin n} (path : Walk p a b) (step : Near b c) (hc : p c) : Walk p a c

/-- Is x strictly between i and j when travelling clockwise? -/
private def inside (i j x : Fin n) : Bool :=
  if i.val < j.val then decide (i.val < x.val ∧ x.val < j.val)
  else decide (i.val < x.val ∨ x.val < j.val)

private theorem start_side : ∀ i j : Fin n, i≠j → succ i≠j → inside i j (succ i)=true := by
  intro i j h k
  have neq : i.val ≠ j.val := fun e => h (Fin.ext e)
  have k' : (succ i).val ≠ j.val := fun e => k (Fin.ext e)
  simp only [inside,succ] at *
  split <;> split <;> simp_all <;> omega

private theorem end_side : ∀ i j : Fin n, i≠j → succ j≠i → inside i j (succ j)=false := by
  intro i j h k
  have neq : i.val ≠ j.val := fun e => h (Fin.ext e)
  have k' : (succ j).val ≠ i.val := fun e => k (Fin.ext e)
  simp only [inside,succ] at *
  split <;> split <;> simp_all <;> omega

private theorem stays_inside (i j a b : Fin n) (step : Near a b)
    (hb₁ : b≠i) (hb₂ : b≠j) (ha : inside i j a = true) :
    inside i j b = true := by
  have hb₁' : b.val≠i.val := fun he => hb₁ (Fin.ext he)
  have hb₂' : b.val≠j.val := fun he => hb₂ (Fin.ext he)
  have hi := i.isLt
  have hj := j.isLt
  have hA := a.isLt
  have hB := b.isLt
  rcases step with h|h|h
  · subst b; exact ha
  · have hh := congrArg Fin.val h
    change (if a.val+1<n then a.val+1 else 0)=b.val at hh
    split at hh <;>
    unfold inside at * <;>
      by_cases dx : i.val<j.val <;> simp [dx] at ha ⊢ <;> omega
  · have hh := congrArg Fin.val h
    change (if b.val+1<n then b.val+1 else 0)=a.val at hh
    split at hh <;>
    unfold inside at * <;>
      by_cases dx : i.val<j.val <;> simp [dx] at ha ⊢ <;> omega

private theorem one_missing (xs : List (Fin n))
    (conn : ∀ a, a ∈ xs → ∀ b, b ∈ xs → Walk (· ∈ xs) a b)
    (cover : ∀ i : Fin n, i ∈ xs ∨ succ i ∈ xs)
    {i j : Fin n} (hi : i ∉ xs) (hj : j ∉ xs) : i=j := by
  apply Classical.byContradiction
  intro hij
  have hsi : succ i ∈ xs := (cover i).resolve_left hi
  have hsj : succ j ∈ xs := (cover j).resolve_left hj
  have hsij : succ i≠j := fun e => hj (e ▸ hsi)
  have hsji : succ j≠i := fun e => hi (e ▸ hsj)
  have w := conn (succ i) hsi (succ j) hsj
  have carry : ∀ b, Walk (· ∈ xs) (succ i) b → inside i j b = true := by
    intro b walk
    induction walk with
    | refl _ => exact start_side i j hij hsij
    | snoc path step hc ih =>
      exact stays_inside i j _ _ step (fun e => hi (e ▸ hc)) (fun e => hj (e ▸ hc)) ih
  have yes := carry _ w
  rw [end_side i j hij hsji] at yes
  contradiction

private theorem subset_length (ys xs : List (Fin n)) (nd : ys.Nodup) (sub : ys ⊆ xs) :
    ys.length ≤ xs.length := by
  induction ys generalizing xs with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨ha, hys⟩ := List.nodup_cons.mp nd
    have hax : a∈xs := sub (by simp)
    have sub' : ys ⊆ xs.erase a := by
      intro b hb
      have hne : b≠a := fun e => ha (e ▸ hb)
      exact (List.mem_erase_of_ne hne).2 (sub (List.mem_cons_of_mem _ hb))
    have shorter := ih _ hys sub'
    rw [List.length_erase_of_mem hax] at shorter
    have pos : 0 < xs.length := List.length_pos_of_mem hax
    simp only [List.length_cons]
    omega

theorem cover_connected_length (xs : List (Fin n))
    (conn : ∀ a, a ∈ xs → ∀ b, b ∈ xs → Walk (· ∈ xs) a b)
    (cover : ∀ i : Fin n, i ∈ xs ∨ succ i ∈ xs) : n-1 ≤ xs.length := by
  have nd : (List.finRange n).Nodup := Bridges.Certificate.nodupIndexed id (fun _ _ h => h)
  have univ : ∀ i : Fin n, i ∈ List.finRange n := fun i => List.mem_ofFn.mpr ⟨i,rfl⟩
  by_cases all : ∀ i : Fin n, i∈xs
  · have h := subset_length (List.finRange n) xs nd (fun {i} _ => all i)
    simp only [List.length_finRange] at h
    omega
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp all
    have sub : (List.finRange n).erase i ⊆ xs := by
      intro j hj
      have ne := (nd.mem_erase_iff.mp hj).1
      apply Classical.byContradiction
      intro h
      exact ne (one_missing xs conn cover h hi)
    have bound := subset_length _ xs (nd.erase _) sub
    simpa only [List.length_erase_of_mem (univ i), List.length_finRange] using bound

end Trihex.Circle
