import Trihex.Model

namespace Trihex.Spokes

def atSite (o : Site) (a b : Int) := Cell.site (o.1+a,o.2+b)
def atUp (o : Site) (a b : Int) := Cell.up (o.1+a,o.2+b)
def atDown (o : Site) (a b : Int) := Cell.down (o.1+a,o.2+b)

/-- At each angular cut, follow the lattice ray on the even-labelled side. -/
def vertex (o : Site) (i : Fin 12) (t : Nat) : Cell :=
  let z : Int := t
  match i.val with
  | 0 | 11 => atSite o z 0
  | 1 | 2 => atSite o 0 z
  | 3 | 4 => atSite o (-z) z
  | 5 | 6 => atSite o (-z) 0
  | 7 | 8 => atSite o 0 (-z)
  | _ => atSite o z (-z)

def face (o : Site) (i : Fin 12) (t : Nat) : Cell :=
  let z : Int := t
  match i.val with
  | 0 => atUp o z 0
  | 1 => atUp o 0 z
  | 2 => atDown o (-1) z
  | 3 => atDown o (-z-1) z
  | 4 => atUp o (-z-1) z
  | 5 => atUp o (-z-1) 0
  | 6 => atDown o (-z-1) (-1)
  | 7 => atDown o (-1) (-z-1)
  | 8 => atUp o 0 (-z-1)
  | 9 => atUp o z (-z-1)
  | 10 => atDown o z (-z-1)
  | _ => atDown o z (-1)

theorem twelve_cases (i : Fin 12) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
    i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
  obtain ⟨i,h⟩ := i
  simp [Fin.ext_iff]; omega

macro "all_angles" i:ident : tactic =>
  `(tactic| rcases twelve_cases $i with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> subst $i)

theorem start (o : Site) (i : Fin 12) : vertex o i 0 = Cell.site o := by
  all_angles i <;> simp [vertex,atSite]

theorem incident (o : Site) (i : Fin 12) (t : Nat) :
    Adj (vertex o i t) (face o i t) ∧ Adj (face o i t) (vertex o i (t+1)) := by
  all_angles i <;> simp [vertex,face,atSite,atUp,atDown,Adj,upCorner,downCorner,Prod.mk.injEq] <;> omega

theorem ray_injective (o : Site) (i : Fin 12) (t u : Nat)
    (h : vertex o i t = vertex o i u) : t=u := by
  all_angles i <;> simp [vertex,atSite,Prod.mk.injEq] at h <;> omega

private theorem escapes_finite {α : Type} (f : Nat → α)
    (inj : ∀ a b, f a = f b → a=b) (xs : List α) (lo : Nat) :
    ∃ n, lo ≤ n ∧ f n ∉ xs := by
  classical
  induction xs generalizing lo with
  | nil => exact ⟨lo, Nat.le_refl _, by simp⟩
  | cons a xs ih =>
    by_cases hit : ∃ j, f j=a
    · obtain ⟨j,hj⟩ := hit
      obtain ⟨n,hn,hfree⟩ := ih (max lo (j+1))
      refine ⟨n, by omega, ?_⟩
      intro hm
      rcases List.mem_cons.mp hm with eq | tail
      · have := inj n j (eq.trans hj.symm); omega
      · exact hfree tail
    · obtain ⟨n,hn,hfree⟩ := ih lo
      exact ⟨n, hn, fun hm => (List.mem_cons.mp hm).elim (fun h => hit ⟨n,h⟩) hfree⟩

/-- Every finite hole containing the central hexagon meets the shell along
each of the twelve infinite zigzags. -/
theorem meets_shell {hs ss : List Cell} (en : IsEnclosure (regionOf hs) (regionOf ss))
    (o : Site) (ho : Cell.site o ∈ hs) (i : Fin 12) :
    ∃ t, face o i t ∈ ss ∨ vertex o i (t+1) ∈ ss := by
  classical
  apply Classical.byContradiction
  intro no
  have allH (t : Nat) : vertex o i t ∈ hs := by
    induction t with
    | zero => rwa [start]
    | succ t ih =>
      have es := incident o i t
      have hf : face o i t ∈ hs := by
        by_cases hf : face o i t ∈ hs
        · exact hf
        · exact False.elim (no ⟨t, Or.inl (en.surrounds _ _ ih es.1 hf)⟩)
      by_cases hv : vertex o i (t+1) ∈ hs
      · exact hv
      · exact False.elim (no ⟨t, Or.inr (en.surrounds _ _ hf es.2 hv)⟩)
  obtain ⟨t,_,ht⟩ := escapes_finite (vertex o i) (ray_injective o i) hs 0
  exact ht (allH t)

end Trihex.Spokes
