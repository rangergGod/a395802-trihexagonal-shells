import Trihex.Model

namespace Trihex

/-- A list containing a specified duplicate-free collection has at least that size. -/
theorem nodup_length_bound {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : ∀ a, a ∈ xs → a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have ha : a ∈ ys := sub _ (by simp)
    have h := ih (ys := ys.erase a) ht (by
      intro b hb
      have hba : b ≠ a := fun H => hn (H ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (sub _ (by simp [hb])))
    have he := List.length_erase_of_mem ha
    have hp := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem has_neighbor {P : Region} {a b : Cell} (p : Within P b a) (hne : a ≠ b) :
    ∃ v, P v ∧ Adj a v := by
  cases p with
  | refl _ => contradiction
  | snoc path edge _ => exact ⟨_, path.finish, adj_symm edge⟩

private theorem three_sites {h : Cell} {a b c : Site} {ss : List Cell}
    (en : IsEnclosure (regionOf [h]) (regionOf ss))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (sa : Cell.site a ∈ ss) (sb : Cell.site b ∈ ss) (sc : Cell.site c ∈ ss)
    (uniq : ∀ f, Adj (.site a) f → Adj (.site b) f → Adj (.site c) f → f = h) :
    5 ≤ ss.length := by
  have qa := en.shell_connected (.site b) sb (.site a) sa
  have qb := en.shell_connected (.site a) sa (.site b) sb
  have qc := en.shell_connected (.site a) sa (.site c) sc
  obtain ⟨fa, sa', ea⟩ := has_neighbor qa (by simpa using hab)
  obtain ⟨fb, sb', eb⟩ := has_neighbor qb (by simpa using Ne.symm hab)
  obtain ⟨fc, sc', ec⟩ := has_neighbor qc (by simpa using Ne.symm hac)
  have notSite {v : Site} {f : Cell} (e : Adj (.site v) f) :
      ∀ w : Site, f ≠ .site w := by rintro w rfl; exact e
  have distinct : fa ≠ fb ∨ fa ≠ fc := by
    by_cases eqb : fa = fb
    · right
      intro eqc
      have E := uniq fa ea (eqb ▸ eb) (eqc ▸ ec)
      exact en.disjoint _ (by simp [regionOf, E]) sa'
    · exact Or.inl eqb
  have count2 {f g : Cell} (hf : regionOf ss f) (hg : regionOf ss g)
      (fg : f ≠ g) (ef : ∀ w, f ≠ .site w) (eg : ∀ w, g ≠ .site w) : 5 ≤ ss.length := by
    have B := nodup_length_bound (xs := [.site a,.site b,.site c,f,g]) (ys := ss)
      (by simp [List.nodup_cons, hab,hac,hbc,fg,Ne.symm (ef _),Ne.symm (eg _)]) (by
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
    exact B
  rcases distinct with h1 | h2
  · exact count2 sa' sb' h1 (notSite ea) (notSite eb)
  · exact count2 sa' sc' h2 (notSite ea) (notSite ec)

private theorem forced {h f : Cell} {ss : List Cell}
    (en : IsEnclosure (regionOf [h]) (regionOf ss)) (e : Adj h f) (ne : f ≠ h) :
    f ∈ ss :=
  en.surrounds h f (by simp [regionOf]) e (by simpa [regionOf] using ne)

set_option maxHeartbeats 1000000 in
theorem one_cell_lower {s : Nat} (hex : Feasible 1 s) : 5 ≤ s := by
  obtain ⟨hs,ss,_,_,hn,rfl,en⟩ := hex
  obtain ⟨h,rfl⟩ := List.length_eq_one_iff.mp hn
  cases h with
  | site v =>
    obtain ⟨x,y⟩ := v
    let five : List Cell := [.up (x,y),.up (x-1,y),.up (x,y-1),.down (x-1,y),.down (x,y-1)]
    have B := nodup_length_bound (xs := five) (ys := ss) (by
      simp [five, List.nodup_cons, Prod.mk.injEq] <;> omega) (by
      intro v hv
      simp only [five,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> apply forced en <;>
        simp [Adj,upCorner,downCorner,Prod.mk.injEq])
    exact B
  | up v =>
    obtain ⟨x,y⟩ := v
    apply three_sites (h := .up (x,y)) (a := (x,y)) (b := (x+1,y)) (c := (x,y+1)) en
    · simp <;> omega
    · simp <;> omega
    · simp <;> omega
    · apply forced en <;> simp [Adj, upCorner]
    · apply forced en <;> simp [Adj, upCorner]
    · apply forced en <;> simp [Adj, upCorner]
    · rintro (⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩) <;>
        simp [Adj,upCorner,downCorner,Prod.mk.injEq] <;> omega
  | down v =>
    obtain ⟨x,y⟩ := v
    apply three_sites (h := .down (x,y)) (a := (x+1,y+1)) (b := (x+1,y)) (c := (x,y+1)) en
    · simp <;> omega
    · simp <;> omega
    · simp <;> omega
    · apply forced en <;> simp [Adj, downCorner]
    · apply forced en <;> simp [Adj, downCorner]
    · apply forced en <;> simp [Adj, downCorner]
    · rintro (⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩) <;>
        simp [Adj,upCorner,downCorner,Prod.mk.injEq] <;> omega
end Trihex
