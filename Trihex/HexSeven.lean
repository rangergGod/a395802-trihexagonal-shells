import Trihex.Upper

/-! # A radius-one lattice hexagon

Six boundary lattice points, five selectable pairs of bridges, and a two-cell
core give every hole size from 2 through 7 with an eleven-cell shell. The
finite roles are checked by kernel reduction. Exterior connectivity is
proved on the entire infinite lattice, using safe rows and columns. -/

namespace Trihex.HexSeven
open Trihex.Bridges

private abbrev site (x y : Int) := Cell.site (x,y)
private abbrev up (x y : Int) := Cell.up (x,y)
private abbrev down (x y : Int) := Cell.down (x,y)

private def wall : Fin 6 → Cell :=
  fun i => [site 1 0, site 0 1, site (-1) 1, site (-1) 0, site 0 (-1), site 1 (-1)][i.val]'(by simp)
private def inner : Fin 5 → Cell :=
  fun i => [up 0 0, down (-1) 0, up (-1) 0, down (-1) (-1), up 0 (-1)][i.val]'(by simp)
private def outer : Fin 5 → Cell :=
  fun i => [down 0 0, up (-1) 1, down (-2) 0, up (-1) (-1), down 0 (-2)][i.val]'(by simp)
private def farContact : Fin 5 → Cell :=
  fun i => [site 1 1, site (-1) 2, site (-2) 1, site (-1) (-1), site 1 (-2)][i.val]'(by simp)

private def core := [site 0 0, down 0 (-1)]
private def marked := core ++ List.ofFn wall ++ List.ofFn inner ++ List.ofFn outer

private def tag (c : Cell) : Kind 5 :=
  if c ∈ core then .core else
    match (List.finRange 6).find? (fun i => wall i = c) with
    | some i => .wall i
    | none =>
      match (List.finRange 5).find? (fun i => inner i = c) with
      | some i => .inner i
      | none =>
        match (List.finRange 5).find? (fun i => outer i = c) with
        | some i => .outer i
        | none => .far

private def kind (c : Cell) : Kind 5 := if c ∈ marked then tag c else .far

private theorem far_iff (c : Cell) : kind c = .far ↔ c ∉ marked := by
  have h : ∀ d ∈ marked, kind d ≠ .far := by decide +kernel
  by_cases hc : c ∈ marked
  · simp [hc, h c hc]
  · simp [kind, hc]

private theorem core_iff (c : Cell) : c ∈ core ↔ kind c = .core := by
  have h : ∀ d ∈ marked, d ∈ core ↔ kind d = .core := by decide +kernel
  by_cases hc : c ∈ marked
  · exact h c hc
  · have hcore : c ∉ core := fun hm => hc (by simp [marked, hm])
    simp [kind, hc, hcore]

private theorem wall_iff (c : Cell) (i : Fin 6) : kind c = .wall i ↔ c = wall i := by
  have h : ∀ d ∈ marked, ∀ j, kind d = .wall j ↔ d = wall j := by decide +kernel
  by_cases hc : c ∈ marked
  · exact h c hc i
  · have hw : c ≠ wall i := by
      rintro rfl
      exact hc ((by decide +kernel : ∀ j, wall j ∈ marked) i)
    simp [kind, hc, hw]

private theorem inner_iff (c : Cell) (i : Fin 5) : kind c = .inner i ↔ c = inner i := by
  have h : ∀ d ∈ marked, ∀ j, kind d = .inner j ↔ d = inner j := by decide +kernel
  by_cases hc : c ∈ marked
  · exact h c hc i
  · have hw : c ≠ inner i := by
      rintro rfl
      exact hc ((by decide +kernel : ∀ j, inner j ∈ marked) i)
    simp [kind, hc, hw]

private theorem outer_iff (c : Cell) (i : Fin 5) : kind c = .outer i ↔ c = outer i := by
  have h : ∀ d ∈ marked, ∀ j, kind d = .outer j ↔ d = outer j := by decide +kernel
  by_cases hc : c ∈ marked
  · exact h c hc i
  · have hw : c ≠ outer i := by
      rintro rfl
      exact hc ((by decide +kernel : ∀ j, outer j ∈ marked) i)
    simp [kind, hc, hw]

private def neighbors : Cell → List Cell
  | .site (x,y) => [up x y, up (x-1) y, up x (y-1),
                     down (x-1) (y-1), down (x-1) y, down x (y-1)]
  | .up (x,y) => [site x y, site (x+1) y, site x (y+1)]
  | .down (x,y) => [site (x+1) (y+1), site (x+1) y, site x (y+1)]

private theorem adj_mem {c d} (h : Adj c d) : d ∈ neighbors c := by
  cases c <;> cases d <;> rename_i v w <;> obtain ⟨x,y⟩ := v <;> obtain ⟨u,v⟩ := w <;>
    simp_all [neighbors, Adj, upCorner, downCorner, site, up, down, Prod.mk.injEq] <;> omega

private theorem core_conn : Connected (fun c => kind c = .core) := by
  let a := site 0 0
  have ha : kind a = .core := by decide +kernel
  have paths : ∀ c, kind c = .core → Within (fun d => kind d = .core) a c := by
    intro c hc
    have hm := (core_iff c).2 hc
    simp only [core, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .refl ha
    · exact (Within.refl ha).snoc (by decide +kernel) hc
  intro c hc d hd
  exact (paths c hc).reverse.trans (paths d hd)

private abbrev E : Region := fun c => kind c = .far

private theorem site_ext (x y : Int) : E (site x y) ↔
    ¬ ((x=0 ∧ y=0) ∨ (x=1 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x= -1 ∧ y=1)
       ∨ (x= -1 ∧ y=0) ∨ (x=0 ∧ y= -1) ∨ (x=1 ∧ y= -1)) := by
  rw [E, far_iff]
  change site x y ∉ [site 0 0, down 0 (-1), site 1 0, site 0 1, site (-1) 1, site (-1) 0,
    site 0 (-1), site 1 (-1), up 0 0, down (-1) 0, up (-1) 0, down (-1) (-1), up 0 (-1),
    down 0 0, up (-1) 1, down (-2) 0, up (-1) (-1), down 0 (-2)] ↔ _
  simp [site, up, down, Prod.mk.injEq]

private theorem up_ext (x y : Int) : E (up x y) ↔
   ¬ ((x=0 ∧ y=0) ∨ (x= -1 ∧ y=0) ∨ (x=0 ∧ y= -1)
        ∨ (x= -1 ∧ y=1) ∨ (x= -1 ∧ y= -1)) := by
  rw [E, far_iff]
  change up x y ∉ [site 0 0, down 0 (-1), site 1 0, site 0 1, site (-1) 1, site (-1) 0,
    site 0 (-1), site 1 (-1), up 0 0, down (-1) 0, up (-1) 0, down (-1) (-1), up 0 (-1),
    down 0 0, up (-1) 1, down (-2) 0, up (-1) (-1), down 0 (-2)] ↔ _
  simp [site, up, down, Prod.mk.injEq]

private theorem down_ext (x y : Int) : E (down x y) ↔
   ¬ ((x=0 ∧ y= -1) ∨ (x= -1 ∧ y=0) ∨ (x= -1 ∧ y= -1)
        ∨ (x=0 ∧ y=0) ∨ (x= -2 ∧ y=0) ∨ (x=0 ∧ y= -2)) := by
  rw [E, far_iff]
  change down x y ∉ [site 0 0, down 0 (-1), site 1 0, site 0 1, site (-1) 1, site (-1) 0,
    site 0 (-1), site 1 (-1), up 0 0, down (-1) 0, up (-1) 0, down (-1) (-1), up 0 (-1),
    down 0 0, up (-1) 1, down (-2) 0, up (-1) (-1), down 0 (-2)] ↔ _
  simp [site, up, down, Prod.mk.injEq]

private theorem stepX {x y : Int} (a : E (site x y)) (b : E (site (x+1) y)) :
    Within E (site x y) (site (x+1) y) := by
  have hf : E (up x y) := by
    rw [site_ext] at a b; rw [up_ext]; omega
  exact ((Within.refl a).snoc (by simp [Adj, upCorner]) hf).snoc
    (by simp [Adj, upCorner]) b

private theorem stepY {x y : Int} (a : E (site x y)) (b : E (site x (y+1))) :
    Within E (site x y) (site x (y+1)) := by
  have hf : E (up x y) := by
    rw [site_ext] at a b; rw [up_ext]; omega
  exact ((Within.refl a).snoc (by simp [Adj, upCorner]) hf).snoc
    (by simp [Adj, upCorner]) b

private abbrev origin := site (-2) (-2)

private theorem alongRow (x : Int) : Within E origin (site x (-2)) := by
  apply alongInt (fun t => site t (-2))
  · intro i; apply (site_ext _ _).2; omega
  · intro i; apply stepX <;> apply (site_ext _ _).2 <;> omega

private theorem alongCol (x y : Int) (good : x < -1 ∨ 1 < x) : Within E origin (site x y) := by
  apply (alongRow x).trans
  apply alongInt (fun t => site x t)
  · intro i; apply (site_ext _ _).2; omega
  · intro i; apply stepY <;> apply (site_ext _ _).2 <;> omega

private theorem toSite (x y : Int) (h : E (site x y)) : Within E origin (site x y) := by
  by_cases good : x < -1 ∨ 1 < x
  · exact alongCol x y good
  have options : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases options with rfl | rfl | rfl
  · have p := alongCol (-2) y (by omega)
    exact p.trans (stepX p.finish h)
  · have p := alongCol (-2) y (by omega)
    have ok : E (site (-1) y) := by rw [site_ext] at *; omega
    exact (p.trans (stepX p.finish ok)).trans (stepX ok h)
  · have p := alongCol 2 y (by omega)
    exact p.trans (stepX h p.finish).reverse

private theorem far_conn : Connected E := by
  have paths : ∀ c, E c → Within E origin c := by
    intro c hc
    cases c with
    | site xy => exact toSite xy.1 xy.2 hc
    | up xy =>
      obtain ⟨x,y⟩ := xy
      have h := (up_ext x y).1 hc
      have someSite : E (site x y) ∨ E (site (x+1) y) ∨ E (site x (y+1)) := by
        simp only [site_ext]; omega
      rcases someSite with hs | hs | hs
      all_goals exact (toSite _ _ hs).snoc (by simp [Adj, upCorner]) hc
    | down xy =>
      obtain ⟨x,y⟩ := xy
      have h := (down_ext x y).1 hc
      have someSite : E (site (x+1) (y+1)) ∨ E (site (x+1) y) ∨ E (site x (y+1)) := by
        simp only [site_ext]; omega
      rcases someSite with hs | hs | hs
      all_goals exact (toSite _ _ hs).snoc (by simp [Adj, downCorner]) hc
  intro a ha b hb
  exact (paths a ha).reverse.trans (paths b hb)

private def cert : Certificate 5 where
  kind := kind
  wall := wall
  inner := inner
  outer := outer
  wall_at := wall_iff
  inner_at := inner_iff
  outer_at := outer_iff
  core_connected := core_conn
  far_connected := far_conn
  inner_left := by decide +kernel
  inner_right := by decide +kernel
  outer_left := by decide +kernel
  outer_right := by decide +kernel
  inner_attaches := by
    have h : ∀ i, kind (site 0 0) = .core ∧ Adj (site 0 0) (inner i) := by decide +kernel
    exact fun i => ⟨_, h i⟩
  outer_attaches := by
    have h : ∀ i, kind (farContact i) = .far ∧ Adj (farContact i) (outer i) := by decide +kernel
    exact fun i => ⟨_, h i⟩
  core_neighbors := by
    intro c d hc hcd
    have h : ∀ u ∈ core, ∀ v ∈ neighbors u, kind v = .core ∨ (∃ i, kind v = .wall i)
            ∨ (∃ i, kind v = .inner i) := by decide +kernel
    exact h c ((core_iff c).2 hc) d (adj_mem hcd)
  inner_neighbors := by
    intro i d hd
    have h : ∀ j, ∀ v ∈ neighbors (inner j), kind v = .core ∨ ∃ i, kind v = .wall i := by decide +kernel
    exact h i d (adj_mem hd)

/-- All six hole sizes in the second plateau have a physical 11-cell shell. -/
theorem feasible_eleven (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 7) : Feasible n 11 := by
  have h := cert.feasible_interval core (by decide +kernel) core_iff (n-2) (by omega)
  have hlen : core.length + (n-2) = n := by change 2+(n-2)=n; omega
  simpa [hlen] using h

end Trihex.HexSeven
