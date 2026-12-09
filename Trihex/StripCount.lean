import Trihex.Containment
import Trihex.Balanced
import Trihex.StripTopology

/-! # The actual list of cells in a balanced extremal strip

The row scan enumerates exactly the cells of the infinite tiling lying in
the strip. Injectivity of horizontal coordinates and disjointness of rows
ensure it counts each cell once. -/

namespace Trihex.Containment.Strip

private theorem scan_iff {mk : Nat → Cell} {l h m : Nat} {c : Cell} :
    c ∈ scan mk l h m ↔ ∃ i, i < m ∧ l ≤ i ∧ i < h ∧ c = mk i := by
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    simp only [scan]
    split <;> rename_i cond
    · rw [List.mem_cons,ih]
      constructor
      · rintro (rfl | ⟨i,hi,hl,hh,rfl⟩)
        · exact ⟨m,by omega,cond.1,cond.2,rfl⟩
        · exact ⟨i,by omega,hl,hh,rfl⟩
      · rintro ⟨i,hi,hl,hh,rfl⟩
        by_cases eq : i=m
        · exact Or.inl (congrArg mk eq)
        · exact Or.inr ⟨i,by omega,hl,hh,rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨i,hi,hl,hh,rfl⟩; exact ⟨i,by omega,hl,hh,rfl⟩
      · rintro ⟨i,hi,hl,hh,rfl⟩; exact ⟨i,by omega,hl,hh,rfl⟩

private theorem scan_nodup (mk : Nat → Cell) (inj : ∀ i j, mk i = mk j → i=j)
    (l h m : Nat) : (scan mk l h m).Nodup := by
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    simp only [scan]
    split
    · refine List.nodup_cons.mpr ⟨?_,ih⟩
      intro bad
      obtain ⟨i,hi,_,_,eq⟩ := scan_iff.mp bad
      have := inj m i eq
      omega
    · exact ih

private theorem rows_iff {row : Nat → List Cell} {m : Nat} {c : Cell} :
    c ∈ rows row m ↔ ∃ j, j < m ∧ c ∈ row j := by
  induction m with
  | zero => simp [rows]
  | succ m ih =>
    simp only [rows,List.mem_append,ih]
    constructor
    · rintro (hc | ⟨j,hj,hc⟩)
      · exact ⟨m,by omega,hc⟩
      · exact ⟨j,by omega,hc⟩
    · rintro ⟨j,hj,hc⟩
      by_cases eq : j=m
      · exact Or.inl (eq ▸ hc)
      · exact Or.inr ⟨j,by omega,hc⟩

private theorem rows_nodup (row : Nat → List Cell) (unique : ∀ j, (row j).Nodup)
    (disjoint : ∀ i j c, c ∈ row i → c ∈ row j → i=j) (m : Nat) :
    (rows row m).Nodup := by
  induction m with
  | zero => simp [rows]
  | succ m ih =>
    apply List.nodup_append.mpr
    refine ⟨unique m, ih, ?_⟩
    rintro c hc _ hh rfl
    obtain ⟨j,hj,hc'⟩ := rows_iff.mp hh
    have := disjoint m j c hc hc'
    omega

private def rowCoord : Cell → Int
  | .site v | .up v | .down v => v.2

private theorem sitesAt_coord (k : Strip) {j c} (hc : c ∈ k.sitesAt j) :
    rowCoord c = k.origin.2+j+1 := by
  obtain ⟨i,_,_,_,rfl⟩ := scan_iff.mp hc
  rfl

private theorem facesAt_coord (k : Strip) {j c} (hc : c ∈ k.facesAt j) :
    rowCoord c = k.origin.2+j := by
  rcases List.mem_append.mp hc with h | h <;>
    obtain ⟨i,_,_,_,rfl⟩ := scan_iff.mp h <;> rfl

theorem sites_nodup (k : Strip) : k.sites.Nodup := by
  apply rows_nodup
  · intro j
    apply scan_nodup
    intro i j eq
    simp only [Cell.site.injEq,Prod.mk.injEq] at eq
    omega
  · intro i j c hi hj
    have := k.sitesAt_coord hi
    have := k.sitesAt_coord hj
    omega

theorem faces_nodup (k : Strip) : k.faces.Nodup := by
  apply rows_nodup
  · intro j
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · apply scan_nodup
      intro i j eq
      simp only [Cell.up.injEq,Prod.mk.injEq] at eq
      omega
    · apply scan_nodup
      intro i j eq
      simp only [Cell.down.injEq,Prod.mk.injEq] at eq
      omega
    · rintro c hc d hd
      obtain ⟨i,_,_,_,rfl⟩ := scan_iff.mp hc
      obtain ⟨j,_,_,_,rfl⟩ := scan_iff.mp hd
      intro eq
      cases eq
  · intro i j c hi hj
    have := k.facesAt_coord hi
    have := k.facesAt_coord hj
    omega

def cells (k : Strip) : List Cell := k.sites ++ k.faces

theorem cells_nodup (k : Strip) : k.cells.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨k.sites_nodup,k.faces_nodup,?_⟩
  intro c hc d hd
  obtain ⟨j,_,hj⟩ := rows_iff.mp hc
  obtain ⟨i,_,_,_,rfl⟩ := scan_iff.mp hj
  obtain ⟨j,_,hj⟩ := rows_iff.mp hd
  rcases List.mem_append.mp hj with h | h <;>
    obtain ⟨i,_,_,_,rfl⟩ := scan_iff.mp h <;> intro eq <;> cases eq

theorem cells_iff (k : Strip) (c : Cell) : c ∈ k.cells ↔ k.inside c := by
  constructor
  · intro hc
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨j,hj,h⟩ := rows_iff.mp h
      obtain ⟨i,hm,hl,hh,rfl⟩ := scan_iff.mp h
      simp only [inside]
      omega
    · obtain ⟨j,hj,h⟩ := rows_iff.mp h
      rcases List.mem_append.mp h with h | h <;>
        obtain ⟨i,hm,hl,hh,rfl⟩ := scan_iff.mp h <;> simp only [inside] <;> omega
  · cases c with
    | site v => exact fun h => List.mem_append_left _ (site_mem h)
    | up v => exact fun h => List.mem_append_right _ (up_mem h)
    | down v => exact fun h => List.mem_append_right _ (down_mem h)

end Trihex.Containment.Strip

namespace Trihex.Balanced

def Strip.shape {p : Nat} (s : Strip) (valid : Valid p s) : StripTopology.Hexagon where
  a := s.u
  b := s.v
  d := s.d
  e := s.e
  proper := by rcases valid with ⟨_,_,_,_,_,_,_,_,_⟩; omega

def Strip.window {p : Nat} (s : Strip) (valid : Valid p s) : Containment.Strip where
  origin := (0,0)
  u := s.u
  v := s.v
  d := s.d
  e := s.e
  hu := by rcases valid with ⟨_,_,_,_,_,_,_,_,_⟩; omega
  hv := by rcases valid with ⟨_,_,_,_,_,_,_,_,_⟩; omega
  hdu := by rcases valid with ⟨_,_,_,_,_,_,_,_,_⟩; omega
  hdv := by rcases valid with ⟨_,_,_,_,_,_,_,_,_⟩; omega
  heu := by rcases valid with ⟨_,_,_,_,_,_,_,_,_⟩; omega
  hev := by rcases valid with ⟨_,_,_,_,_,_,_,_,_⟩; omega
  hwidth := by rcases valid with ⟨_,_,_,_,_,_,_,_,_⟩; omega

theorem Strip.window_filled {p : Nat} (s : Strip) (valid : Valid p s) (c : Cell) :
    c ∈ (s.window valid).cells ↔ (s.shape valid).filled c := by
  rw [Containment.Strip.cells_iff]
  cases c with
  | site xy | up xy | down xy =>
    obtain ⟨x,y⟩ := xy
    simp only [window,shape,Containment.Strip.inside,StripTopology.Hexagon.filled,
      StripTopology.Hexagon.strict,StripTopology.Hexagon.closed,Int.sub_zero]
    omega

/-- An actual duplicate-free finite enumeration of the maximal hole, whose
size is exactly the capacity. -/
theorem filled_enumeration {p : Nat} (hp : p = 6 ∨ 8 ≤ p) :
    ∃ cs : List Cell, cs.Nodup ∧ cs.length = capacity p ∧
      ∀ c, c ∈ cs ↔ ((balanced p).shape (balanced_valid hp)).filled c := by
  let s := balanced p
  let valid := balanced_valid hp
  let k := s.window valid
  refine ⟨k.cells,k.cells_nodup,?_,s.window_filled valid⟩
  rw [Containment.Strip.cells,List.length_append,k.sites_length,k.faces_length]
  exact balanced_cells hp

end Trihex.Balanced
