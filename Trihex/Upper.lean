import Trihex.Model

/-! # Replacing independent boundary bridges

The geometric input is a labelled chain of boundary sites in the actual
trihexagonal incidence graph. Each edge of the chain has two physical bridge
cells. The certificate records adjacency, a connected inner core, a connected
exterior core, and the local conditions at the interface. Its conclusions
contain no connectivity assumptions about the *swapped* hole, shell, or
exterior. -/

namespace Trihex
namespace Bridges

inductive Kind (m : Nat) where
  | core | wall (i : Fin (m+1)) | inner (i : Fin m)
  | outer (i : Fin m) | far
  deriving DecidableEq

/-- A polygon with one boundary edge left unbridged has `m+1` wall sites and
`m` interchangeable bridge pairs. Cells not involved in a swap belong to
one of the two connected cores. -/
structure Certificate (m : Nat) where
  kind : Cell → Kind m
  wall : Fin (m+1) → Cell
  inner : Fin m → Cell
  outer : Fin m → Cell
  wall_at : ∀ c i, kind c = .wall i ↔ c = wall i
  inner_at : ∀ c i, kind c = .inner i ↔ c = inner i
  outer_at : ∀ c i, kind c = .outer i ↔ c = outer i
  core_connected : Connected (fun c => kind c = .core)
  far_connected : Connected (fun c => kind c = .far)
  inner_left : ∀ i, Adj (wall i.castSucc) (inner i)
  inner_right : ∀ i, Adj (inner i) (wall i.succ)
  outer_left : ∀ i, Adj (wall i.castSucc) (outer i)
  outer_right : ∀ i, Adj (outer i) (wall i.succ)
  inner_attaches : ∀ i, ∃ c, kind c = .core ∧ Adj c (inner i)
  outer_attaches : ∀ i, ∃ c, kind c = .far ∧ Adj c (outer i)
  core_neighbors : ∀ c d, kind c = .core → Adj c d →
    kind d = .core ∨ (∃ i, kind d = .wall i) ∨ (∃ i, kind d = .inner i)
  inner_neighbors : ∀ i d, Adj (inner i) d →
    kind d = .core ∨ ∃ j, kind d = .wall j

namespace Certificate

variable {m : Nat} (P : Certificate m) (choose : Fin m → Bool)

def hole : Region := fun c => match P.kind c with
  | .core => True
  | .inner i => choose i = false
  | _ => False

def shell : Region := fun c => match P.kind c with
  | .wall _ => True
  | .inner i => choose i = true
  | .outer i => choose i = false
  | _ => False

def bridge (i : Fin m) : Cell := if choose i then P.inner i else P.outer i

private theorem wall_kind (i) : P.kind (P.wall i) = .wall i := (P.wall_at _ _).2 rfl
private theorem inner_kind (i) : P.kind (P.inner i) = .inner i := (P.inner_at _ _).2 rfl
private theorem outer_kind (i) : P.kind (P.outer i) = .outer i := (P.outer_at _ _).2 rfl

private theorem wall_mem (i) : P.shell choose (P.wall i) := by simp [shell, P.wall_kind]
private theorem bridge_mem (i) : P.shell choose (P.bridge choose i) := by
  cases h : choose i <;> simp [bridge, shell, h, P.inner_kind, P.outer_kind]
private theorem left_edge (i) : Adj (P.wall i.castSucc) (P.bridge choose i) := by
  cases h : choose i <;> simp [bridge, h, P.inner_left, P.outer_left]
private theorem right_edge (i) : Adj (P.bridge choose i) (P.wall i.succ) := by
  cases h : choose i <;> simp [bridge, h, P.inner_right, P.outer_right]

private theorem wall_path (j : Nat) (hj : j ≤ m) :
    Within (P.shell choose) (P.wall 0) (P.wall ⟨j, by omega⟩) := by
  induction j with
  | zero => exact .refl (P.wall_mem choose 0)
  | succ j ih =>
    let i : Fin m := ⟨j, by omega⟩
    have before : Within (P.shell choose) (P.wall 0) (P.wall i.castSucc) :=
      ih (by omega)
    exact (before.snoc (P.left_edge choose i) (P.bridge_mem choose i)).snoc
      (P.right_edge choose i) (P.wall_mem choose i.succ)

private theorem shell_path (c : Cell) (hc : P.shell choose c) :
    Within (P.shell choose) (P.wall 0) c := by
  cases h : P.kind c with
  | core | far => simp [shell, h] at hc
  | wall i =>
    rw [(P.wall_at c i).1 h]
    exact P.wall_path choose i.val (by omega)
  | inner i =>
    have hi : choose i = true := by simpa [shell, h] using hc
    have toBridge := (P.wall_path choose i.val (by omega)).snoc
      (P.left_edge choose i) (P.bridge_mem choose i)
    simpa [bridge, hi, (P.inner_at c i).1 h] using toBridge
  | outer i =>
    have hi : choose i = false := by simpa [shell, h] using hc
    have toBridge := (P.wall_path choose i.val (by omega)).snoc
      (P.left_edge choose i) (P.bridge_mem choose i)
    simpa [bridge, hi, (P.outer_at c i).1 h] using toBridge

private theorem connectedByAttachments {Q R : Region} (hQ : Connected Q)
    (hsub : ∀ c, Q c → R c)
    (attach : ∀ c, R c → ∃ v, Q v ∧ Within R v c) : Connected R := by
  intro a ha b hb
  obtain ⟨u, hu, pa⟩ := attach a ha
  obtain ⟨v, hv, pb⟩ := attach b hb
  have mid := (hQ u hu v hv).mono hsub
  exact (pa.reverse.trans mid).trans pb

/-- Every simultaneous assignment of sides gives a valid enclosure in the
infinite graph, preserving all three connected regions and sealing the hole. -/
theorem enclosure : IsEnclosure (P.hole choose) (P.shell choose) := by
  have hcsub : ∀ c, P.kind c = .core → P.hole choose c := by
    intro c h; simp [hole, h]
  have hfsub : ∀ c, P.kind c = .far → Exterior (P.hole choose) (P.shell choose) c := by
    intro c h; simp [Exterior, hole, shell, h]
  constructor
  · intro c hc hs
    cases h : P.kind c <;> simp_all [hole, shell]
  · apply connectedByAttachments P.core_connected hcsub
    intro c hc
    cases h : P.kind c with
    | core => exact ⟨c, h, .refl hc⟩
    | inner i =>
      obtain ⟨v, hv, edge⟩ := P.inner_attaches i
      exact ⟨v, hv, (Within.refl (hcsub v hv)).snoc (by simpa [(P.inner_at c i).1 h] using edge) hc⟩
    | wall _ | outer _ | far => simp [hole, h] at hc
  · intro a ha b hb
    exact (P.shell_path choose a ha).reverse.trans (P.shell_path choose b hb)
  · intro x y hx edge hy
    cases h : P.kind x with
    | core =>
      rcases P.core_neighbors x y h edge with hcore | ⟨j, hw⟩ | ⟨j, hi⟩
      · exact False.elim (hy (hcsub _ hcore))
      · simp [shell, hw]
      · cases hh : choose j <;> simp_all [hole, shell]
    | inner i =>
      rw [(P.inner_at x i).1 h] at edge
      rcases P.inner_neighbors i y edge with hcore | ⟨j, hw⟩
      · exact False.elim (hy (hcsub _ hcore))
      · simp [shell, hw]
    | wall _ | outer _ | far => simp [hole, h] at hx
  · apply connectedByAttachments P.far_connected hfsub
    intro c hc
    cases h : P.kind c with
    | far => exact ⟨c, h, .refl hc⟩
    | outer i =>
      obtain ⟨v, hv, edge⟩ := P.outer_attaches i
      exact ⟨v, hv, (Within.refl (hfsub v hv)).snoc (by simpa [(P.outer_at c i).1 h] using edge) hc⟩
    | core | wall _ => simp [Exterior, hole, shell, h] at hc
    | inner i => cases hi : choose i <;> simp [Exterior, hole, shell, h, hi] at hc

theorem nodupIndexed {α : Type} {n : Nat} (f : Fin n → α)
    (hinj : ∀ i j, f i = f j → i = j) : (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i, he⟩ := List.mem_ofFn.mp h
      have him := congrArg Fin.val (hinj i.succ 0 he)
      simp at him
    · apply ih
      intro i j he
      exact Fin.succ_inj.mp (hinj i.succ j.succ he)

private def shellCells : List Cell :=
  List.ofFn P.wall ++ List.ofFn (P.bridge choose)

private theorem shellCells_mem (c) : c ∈ P.shellCells choose ↔ P.shell choose c := by
  simp only [shellCells, List.mem_append, List.mem_ofFn]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact P.wall_mem choose i
    · exact P.bridge_mem choose i
  · intro hc
    cases h : P.kind c with
    | core | far => simp [shell, h] at hc
    | wall i => exact Or.inl ⟨i, ((P.wall_at c i).1 h).symm⟩
    | inner i =>
      have hi : choose i = true := by simpa [shell, h] using hc
      exact Or.inr ⟨i, by simp [bridge, hi, (P.inner_at c i).1 h]⟩
    | outer i =>
      have hi : choose i = false := by simpa [shell, h] using hc
      exact Or.inr ⟨i, by simp [bridge, hi, (P.outer_at c i).1 h]⟩

private theorem shellCells_nodup : (P.shellCells choose).Nodup := by
  apply List.nodup_append.2
  refine ⟨nodupIndexed _ ?_, nodupIndexed _ ?_, ?_⟩
  · intro i j he
    have hh := congrArg P.kind he
    simpa [P.wall_kind] using hh
  · intro i j he
    have hh := congrArg P.kind he
    cases hi : choose i <;> cases hj : choose j <;>
      simp [bridge, hi, hj, P.outer_kind, P.inner_kind] at hh <;> exact hh
  · intro c hc d hd he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    have hh := congrArg P.kind he
    cases hj : choose j <;> simp [bridge, hj, P.outer_kind, P.inner_kind, P.wall_kind] at hh

/-- If the immutable core has `N` cells, every hole size from `N` to
`N+m` is realized using exactly `2*m+1` shell cells. The discarded bridge
triangles can be chosen one by one, and the exterior is the actual
complement in the infinite tiling. -/
theorem feasible_interval (core : List Cell) (hn : core.Nodup)
    (core_spec : ∀ c, c ∈ core ↔ P.kind c = .core)
    (k : Nat) (hk : k ≤ m) : Feasible (core.length+k) (2*m+1) := by
  let choice : Fin m → Bool := fun i => decide (k ≤ i.val)
  let lift : Fin k → Fin m := fun i => ⟨i.val, by omega⟩
  let remain : Fin k → Cell := fun i => P.inner (lift i)
  let hs := core ++ List.ofFn remain
  have hh : regionOf hs = P.hole choice := by
    funext c
    apply propext
    change (c ∈ core ++ List.ofFn remain) ↔ _
    rw [List.mem_append, List.mem_ofFn]
    constructor
    · rintro (hc | ⟨i, rfl⟩)
      · simp [hole, (core_spec c).1 hc]
      · simp [remain, hole, P.inner_kind, choice, lift]
    · intro hc
      cases h : P.kind c with
      | core => exact Or.inl ((core_spec _).2 h)
      | inner i =>
        have hi : i.val < k := by simpa [hole, h, choice] using hc
        exact Or.inr ⟨⟨i.val, hi⟩, ((P.inner_at c i).1 h).symm⟩
      | outer _ | wall _ | far => simp [hole, h] at hc
  have hsnd : hs.Nodup := by
    apply List.nodup_append.2
    refine ⟨hn, nodupIndexed remain ?_, ?_⟩
    · intro i j he
      have hh := congrArg P.kind he
      have eq : lift i = lift j := by simpa [remain, P.inner_kind] using hh
      exact Fin.ext (congrArg (fun (a : Fin m) => a.val) eq)
    · intro c hc d hd he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      have bad := congrArg P.kind he
      simp [remain, (core_spec c).1 hc, P.inner_kind] at bad
  have ssEq : regionOf (P.shellCells choice) = P.shell choice :=
    funext fun c => propext (P.shellCells_mem choice c)
  refine ⟨hs, P.shellCells choice, hsnd, P.shellCells_nodup choice, ?_, ?_, ?_⟩
  · simp [hs]
  · simp [shellCells]; omega
  · rw [hh, ssEq]
    exact P.enclosure choice

end Certificate
end Bridges
end Trihex
