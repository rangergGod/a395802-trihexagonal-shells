import Trihex.SingleLower

namespace Trihex.Single

abbrev h0 := Cell.up (0,0)
abbrev a0 := Cell.site (0,0)
abbrev a1 := Cell.site (1,0)
abbrev a2 := Cell.site (0,1)
abbrev b1 := Cell.down (0,-1)
abbrev b2 := Cell.down (-1,0)

def holes : List Cell := [h0]
def shell : List Cell := [a0,a1,a2,b1,b2]
abbrev H := regionOf holes
abbrev S := regionOf shell
abbrev E := Exterior H S

private theorem connected_from {P : Region} (root : Cell)
    (h : ∀ c, P c → Within P root c) : Connected P :=
  fun a ha b hb => (h a ha).reverse.trans (h b hb)

private theorem shell_conn : Connected S := by
  apply connected_from a0
  have p : Within S a0 a0 := .refl (by decide +kernel)
  have q1 : Within S a0 b1 := p.snoc (by decide +kernel) (by decide +kernel)
  have q2 : Within S a0 b2 := p.snoc (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [S,regionOf,shell,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact p
  · exact q1.snoc (by decide +kernel) (by decide +kernel)
  · exact q2.snoc (by decide +kernel) (by decide +kernel)
  · exact q1
  · exact q2

private theorem exteriorSite (x y : Int) :
    E (.site (x,y)) ↔ ¬ ((x=0 ∧ y=0) ∨ (x=1 ∧ y=0) ∨ (x=0 ∧ y=1)) := by
  simp [E,Exterior,H,S,regionOf,holes,shell,Prod.mk.injEq]

private theorem exteriorUp (x y : Int) :
    E (.up (x,y)) ↔ ¬ (x=0 ∧ y=0) := by
  simp [E,Exterior,H,S,regionOf,holes,shell,Prod.mk.injEq]

private theorem siteStepX {x y : Int}
    (h0 : E (.site (x,y))) (h1 : E (.site (x+1,y))) (hm : E (.up (x,y))) :
    Within E (.site (x,y)) (.site (x+1,y)) :=
  ((Within.refl h0).snoc (by simp [Adj,upCorner]) hm).snoc (by simp [Adj,upCorner]) h1

private theorem siteStepY {x y : Int}
    (h0 : E (.site (x,y))) (h1 : E (.site (x,y+1))) (hm : E (.up (x,y))) :
    Within E (.site (x,y)) (.site (x,y+1)) :=
  ((Within.refl h0).snoc (by simp [Adj,upCorner]) hm).snoc (by simp [Adj,upCorner]) h1

abbrev root := Cell.site (-1,-1)

private theorem alongRow (x : Int) : Within E root (.site (x,-1)) := by
  apply alongInt (fun t => .site (t,-1))
  · intro i; apply (exteriorSite _ _).2; omega
  · intro i; apply siteStepX <;> first | apply (exteriorSite _ _).2; omega | apply (exteriorUp _ _).2; omega

private theorem goodColumn (x y : Int) (good : x < 0 ∨ 1 < x) :
    Within E root (.site (x,y)) := by
  apply (alongRow x).trans
  apply alongInt (fun t => .site (x,t))
  · intro i; apply (exteriorSite _ _).2; omega
  · intro i; apply siteStepY <;> first | apply (exteriorSite _ _).2; omega | apply (exteriorUp _ _).2; omega

private theorem toSite (x y : Int) (he : E (.site (x,y))) :
    Within E root (.site (x,y)) := by
  by_cases h : x < 0 ∨ 1 < x
  · exact goodColumn _ _ h
  · have options : x=0 ∨ x=1 := by omega
    rcases options with rfl | rfl
    · have p := goodColumn (-1) y (by omega)
      apply p.trans
      apply siteStepX (x := -1)
      · exact p.finish
      · exact he
      · apply (exteriorUp _ _).2; omega
    · have p := goodColumn 2 y (by omega)
      apply p.trans
      apply Within.reverse
      apply siteStepX (x := 1)
      · exact he
      · exact p.finish
      · apply (exteriorUp _ _).2; omega

private theorem outside_conn : Connected E := by
  apply connected_from root
  intro c hc
  cases c with
  | site v => exact toSite v.1 v.2 hc
  | up v =>
    obtain ⟨x,y⟩ := v
    have valid := (exteriorUp _ _).1 hc
    have some : E (.site (x,y)) ∨ E (.site (x+1,y)) ∨ E (.site (x,y+1)) := by
      simp only [exteriorSite]; omega
    rcases some with h | h | h
    all_goals exact (toSite _ _ h).snoc (by simp [Adj,upCorner]) hc
  | down v =>
    obtain ⟨x,y⟩ := v
    have some : E (.site (x+1,y+1)) ∨ E (.site (x+1,y)) ∨ E (.site (x,y+1)) := by
      simp only [exteriorSite]; omega
    rcases some with h | h | h
    all_goals exact (toSite _ _ h).snoc (by simp [Adj,downCorner]) hc

theorem enclosure : IsEnclosure H S := by
  constructor
  · intro c hc
    simp [H,regionOf,holes] at hc
    subst c; decide +kernel
  · intro a ha b hb
    simp [H,regionOf,holes] at ha hb
    subst a; subst b; exact .refl (by decide +kernel)
  · exact shell_conn
  · intro a b ha edge _
    simp [H,regionOf,holes] at ha
    subst a
    cases b with
    | site v =>
      change upCorner v (0,0) at edge
      rcases edge with rfl | rfl | rfl <;> decide +kernel
    | up _ | down _ => exact False.elim edge
  · exact outside_conn

theorem feasible : Feasible 1 5 :=
  ⟨holes,shell,by decide +kernel,by decide +kernel,rfl,rfl,enclosure⟩

/-- Unconditional optimum in the infinite incidence graph. -/
theorem minimum : IsMinimum 1 5 := ⟨feasible, fun _ => one_cell_lower⟩

end Trihex.Single
