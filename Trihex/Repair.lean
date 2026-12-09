import Trihex.Compression

/-! # Repairing one exceptional diagonal on a closed incidence walk -/

namespace Trihex.Compression
open CycleExtraction Lower

private theorem head_append (xs ys : List Cell) (z : Cell) :
    (xs++ys).headD z=xs.headD (ys.headD z) := by cases xs <;> rfl

private theorem repair (a b mid z : Cell) (xs : List Cell) (nd : xs.Nodup)
    (edges : Valid (fun x y => Adj x y ∨ (x=a ∧ y=b)) xs z)
    (patch : Adj a b ∨ (Adj a mid ∧ Adj mid b)) :
    ∃ rs : List Cell, rs.headD z=xs.headD z ∧ Valid Adj rs z ∧ rs ⊆ mid::xs ∧ xs.length ≤ rs.length ∧
      rs.length ≤ xs.length+(if a∈xs then 1 else 0) ∧
      ∀ w : Cell → Cell → Nat,
        (¬ Adj a b → w a b%2=(w a mid+w mid b)%2) →
        weight w xs z%2=weight w rs z%2 := by
  induction xs with
  | nil => exact ⟨[],rfl,trivial,by simp,by simp,by simp,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨out,head,path,inc,lower,len,cost⟩ := ih (List.nodup_cons.mp nd).2 edges.2
    have lift : out ⊆ mid::x::xs := by
      intro q h
      rcases List.mem_cons.mp (inc h) with rfl|h
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    by_cases ord : Adj x (xs.headD z)
    · refine ⟨x::out,rfl,⟨by rw [head]; exact ord,path⟩,List.cons_subset.mpr ⟨by simp,lift⟩,by simp; omega,?_,?_⟩
      · by_cases h : a∈xs <;> by_cases e : a=x <;> simp_all <;> omega
      · intro w law
        have key := cost w law
        simp only [weight,head]
        omega
    · obtain ⟨eq,target⟩ := edges.1.resolve_left ord
      subst x
      have hnot : ¬Adj a b := fun h => ord (target ▸ h)
      obtain ⟨am,mb⟩ := patch.resolve_left hnot
      refine ⟨a::mid::out,rfl,⟨am,⟨by rw [head,target]; exact mb,path⟩⟩,?_,by simp; omega,?_,?_⟩
      · exact List.cons_subset.mpr ⟨by simp,List.cons_subset.mpr ⟨by simp,lift⟩⟩
      · have notIn := (List.nodup_cons.mp nd).1
        simp [notIn] at len
        simp; omega
      · intro w law
        have db := law hnot
        have key := cost w law
        simp only [weight,List.headD_cons,head,target]
        omega

private theorem has_site (xs : List Cell) (z : Cell) (ne : xs ≠ [])
    (closed : xs.headD z=z) (path : Valid Adj xs z) : ∃ o, Cell.site o∈xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [List.headD_cons] at closed
    subst x
    cases z with
    | site o => exact ⟨o,by simp⟩
    | up v | down v =>
      cases xs with
      | nil => exact False.elim path.1
      | cons f rest =>
        cases f with
        | site o => exact ⟨o,by simp⟩
        | up _ | down _ => exact False.elim path.1

/-- Compress a simple cycle with at most one exceptional directed edge. An
ordinary two-edge replacement for that edge is a parameter; only a genuinely
nonordinary edge needs its replacement to preserve the chosen crossing parity. -/
theorem project_cycle (a b mid z : Cell) (xs : List Cell) (nd : xs.Nodup) (ne : xs ≠ [])
    (closed : xs.headD z=z) (edges : Valid (fun x y => Adj x y ∨ (x=a ∧ y=b)) xs z)
    (patch : Adj a b ∨ (Adj a mid ∧ Adj mid b)) :
    ∃ o ds, finish o ds=o ∧ ds.length ≤ (xs.length+1)/2 ∧ Cell.site o∈mid::xs ∧
      (∀ v∈sources o ds, Cell.site v∈mid::xs) ∧
      ∀ wc : Cell → Cell → Nat, ∀ ws : Site → Site → Nat,
      (¬ Adj a b → wc a b%2=(wc a mid+wc mid b)%2) →
      (∀ u f v, .site u∈mid::xs → f∈mid::xs → .site v∈mid::xs →
        Adj (.site u) f → Adj f (.site v) → (wc (.site u) f+wc f (.site v))%2=ws u v%2) →
      (∀ v, ws v v%2=0) → weight wc xs z%2=weight ws (sources o ds) o%2 := by
  obtain ⟨rs,head,path,sub,lower,len,cost⟩ := repair a b mid z xs nd edges patch
  have rn : rs ≠ [] := by
    intro h
    rw [h] at lower
    exact ne (List.length_eq_zero_iff.mp (by simpa using lower))
  obtain ⟨o,ho⟩ := has_site rs z rn (head.trans closed) path
  obtain ⟨pre,post,hr⟩ := List.append_of_mem ho
  subst rs
  have initial : pre.headD (.site o)=z := by simpa only [head_append,List.headD_cons] using head.trans closed
  have halves := (valid_append ..).1 path
  have around : Valid Adj ((.site o::post)++pre) (.site o) :=
    (valid_append ..).2 ⟨by rw [initial]; exact halves.2,halves.1⟩
  obtain ⟨ds,sh⟩ := compress_path o o _ rfl around
  have subset : (.site o :: post) ++ pre ⊆ mid::xs := by
    intro q h
    rcases List.mem_append.mp h with h|h
    · exact sub (List.mem_append_right _ h)
    · exact sub (List.mem_append_left _ h)
  refine ⟨o,ds,sh.finish_eq,?_,subset (by simp),fun _ h => subset (sh.sources_included h),?_⟩
  · have h := sh.length
    simp only [List.length_append,List.length_cons] at len h
    split at len <;> omega
  · intro wc ws diagonal turn stay
    have use (q : Cell) (h : q∈.site o :: ((.site o :: post) ++ pre)) : q∈mid::xs := by
      rcases List.mem_cons.mp h with rfl|h
      · exact subset (by simp)
      · exact subset h
    have he := sh.cost_eq wc ws (fun x f y hx hf hy => turn x f y (use _ hx) (subset hf) (use _ hy)) stay
    have swap : weight wc (pre++ .site o :: post) z = weight wc ((.site o::post)++pre) (.site o) := by
      simp only [weight_append,initial,List.headD_cons,Nat.add_comm]
    rw [←he,←swap]
    exact cost wc diagonal

end Trihex.Compression
