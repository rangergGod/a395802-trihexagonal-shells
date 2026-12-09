import Trihex

#check @Trihex.minimum_all
#check @Trihex.minimum_formula
#print axioms Trihex.minimum_all
#print axioms Trihex.minimum_formula
#print axioms Trihex.squareCorrection_iff
#print axioms Trihex.hexCorrection_iff

open Trihex

private theorem valueCertificate (n p : Nat) (hn : 0<n) (hp : 0<p)
    (lo : capacity (p-1) < n) (hi : n ≤ capacity p) : closedValue n=2*p-1 := by
  have u := (threshold_spec hn).1 hi
  have h : ¬threshold n ≤ p-1 := fun h => Nat.not_le_of_gt lo ((threshold_spec hn).2 h)
  have eq : threshold n=p := by omega
  simp only [closedValue,eq]

/-- The published 22-term table, checked by capacity bounds on each side. -/
example : ((List.range 22).map (fun i => closedValue (i+1))) =
    [5,11,11,11,11,11,11,15,15,15,15,15,17,17,17,17,19,19,19,19,21,21] := by
  change [closedValue 1, closedValue 2, closedValue 3, closedValue 4, closedValue 5, closedValue 6, closedValue 7, closedValue 8, closedValue 9, closedValue 10, closedValue 11, closedValue 12, closedValue 13, closedValue 14, closedValue 15, closedValue 16, closedValue 17, closedValue 18, closedValue 19, closedValue 20, closedValue 21, closedValue 22] = _
  rw [valueCertificate 1 3 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 2 6 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 3 6 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 4 6 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 5 6 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 6 6 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 7 6 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 8 8 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 9 8 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 10 8 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 11 8 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 12 8 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 13 9 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 14 9 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 15 9 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 16 9 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 17 10 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 18 10 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 19 10 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 20 10 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 21 11 (by decide) (by decide) (by decide) (by decide)]
  rw [valueCertificate 22 11 (by decide) (by decide) (by decide) (by decide)]

/-- A concrete test beyond the published table. -/
example : IsMinimum 31 23 ∧ (23*23+6)/18 < 31 := by
  have h := minimum_all (n:=31) (by decide)
  have v := valueCertificate 31 12 (by decide) (by decide) (by decide) (by decide)
  rw [v] at h
  exact ⟨h,by decide⟩
