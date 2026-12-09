import Trihex.Model
import Trihex.Lower
import Trihex.CycleExtraction

/-! # Compressing walks in the trihexagonal incidence graph

An ordinary site-face-site visit either retraces an edge or projects to a
single directed triangular-lattice step. The removal is independent of
any chosen ray. The parity theorem below applies to any pair of weights
satisfying the local two-edge replacement rule on the vertices used.
-/

namespace Trihex.Compression

open Lower CycleExtraction

def step (d : Direction) (v : Site) : Site := (v.1+dx d,v.2+dy d)

def sources (o : Site) : List Direction → List Site
  | [] => []
  | d::ds => o :: sources (step d o) ds

def finish (o : Site) : List Direction → Site
  | [] => o
  | d::ds => finish (step d o) ds

theorem finish_net (o : Site) (ds : List Direction) :
    finish o ds = (o.1+(project dx ds).net,o.2+(project dy ds).net) := by
  induction ds generalizing o with
  | nil => simp [finish,project]
  | cons d ds ih =>
    simp only [finish,ih,step,project]
    apply Prod.ext <;> dsimp <;> omega

theorem sources_head (o : Site) (ds : List Direction) :
    (sources o ds).headD (finish o ds) = o := by cases ds <;> rfl

private theorem direction_of_turn {a b : Site} {f : Cell}
    (h : Adj (.site a) f) (k : Adj f (.site b)) :
    b=a ∨ ∃ d, step d a = b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  have six : (u=x ∧ v=y) ∨ (u=x+1 ∧ v=y) ∨ (u=x ∧ v=y+1) ∨
      (u=x-1 ∧ v=y+1) ∨ (u=x-1 ∧ v=y) ∨ (u=x ∧ v=y-1) ∨ (u=x+1 ∧ v=y-1) := by
    cases f with
    | site _ => contradiction
    | up q | down q =>
      obtain ⟨s,t⟩ := q
      simp only [Adj,upCorner,downCorner,Prod.mk.injEq] at h k
      rcases h with h|h|h <;> rcases k with k|k|k <;> omega
  rcases six with h|h|h|h|h|h|h
  · exact Or.inl (Prod.ext h.1 h.2)
  · refine Or.inr ⟨.east,?_⟩
    apply Prod.ext <;> dsimp [step,dx,dy] <;> omega
  · refine Or.inr ⟨.north,?_⟩
    apply Prod.ext <;> dsimp [step,dx,dy] <;> omega
  · refine Or.inr ⟨.northWest,?_⟩
    apply Prod.ext <;> dsimp [step,dx,dy] <;> omega
  · refine Or.inr ⟨.west,?_⟩
    apply Prod.ext <;> dsimp [step,dx,dy] <;> omega
  · refine Or.inr ⟨.south,?_⟩
    apply Prod.ext <;> dsimp [step,dx,dy] <;> omega
  · refine Or.inr ⟨.southEast,?_⟩
    apply Prod.ext <;> dsimp [step,dx,dy] <;> omega
/-- A witness recording each local compression in an ordinary path. -/
inductive Shortcut : Site → Site → List Cell → List Direction → Prop where
  | nil (a : Site) : Shortcut a a [] []
  | back {a z f xs ds} : Adj (.site a) f → Adj f (.site a) → Shortcut a z xs ds →
      Shortcut a z (.site a :: f :: xs) ds
  | move {a z f d xs ds} : Adj (.site a) f → Adj f (.site (step d a)) →
      Shortcut (step d a) z xs ds → Shortcut a z (.site a :: f :: xs) (d::ds)

private theorem next_site {a : Site} {f t : Cell} (h : Adj (.site a) f) (k : Adj f t) :
    ∃ b, t = .site b := by cases f <;> cases t <;> simp_all [Adj]

private theorem compress_aux (n : Nat) (a z : Site) (xs : List Cell) (hlen : xs.length ≤ n)
    (head : xs.headD (.site z) = .site a) (path : Valid Adj xs (.site z)) :
    ∃ ds, Shortcut a z xs ds := by
  induction n generalizing a xs with
  | zero =>
    obtain rfl : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp at head
    exact ⟨[],head ▸ Shortcut.nil z⟩
  | succ n ih =>
    cases xs with
    | nil =>
      simp at head
      exact ⟨[],head ▸ Shortcut.nil z⟩
    | cons v xs =>
      simp only [List.headD_cons] at head
      subst v
      cases xs with
      | nil => exact False.elim path.1
      | cons f rest =>
        obtain ⟨b,hb⟩ := next_site path.1 path.2.1
        have tail := ih b rest (by simp at hlen; omega) hb path.2.2
        obtain ⟨ds,sh⟩ := tail
        have h₂ := path.2.1
        rw [hb] at h₂
        rcases direction_of_turn path.1 h₂ with rfl | ⟨d,eq⟩
        · exact ⟨ds,.back path.1 h₂ sh⟩
        · subst b
          exact ⟨d::ds,.move path.1 h₂ sh⟩

theorem compress_path (a z : Site) (xs : List Cell)
    (head : xs.headD (.site z) = .site a) (path : Valid Adj xs (.site z)) :
    ∃ ds, Shortcut a z xs ds :=
  compress_aux xs.length a z xs (Nat.le_refl _) head path

namespace Shortcut

theorem length {a z xs ds} (h : Shortcut a z xs ds) : 2*ds.length ≤ xs.length := by
  induction h <;> simp_all <;> omega

theorem finish_eq {a z xs ds} (h : Shortcut a z xs ds) : finish a ds = z := by
  induction h <;> simp_all [finish]

theorem sources_included {a z xs ds} (h : Shortcut a z xs ds) {v : Site}
    (mem : v∈sources a ds) : Cell.site v∈xs := by
  induction h with
  | nil => simp [sources] at mem
  | back _ _ _ ih => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih mem))
  | move _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|ht
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih ht))

private theorem start_mem {a z xs ds} (h : Shortcut a z xs ds) :
    Cell.site a ∈ .site z :: xs := by cases h <;> simp

private theorem widen {q z a f : Cell} {xs : List Cell} (h : q ∈ z::xs) :
    q ∈ z::a::f::xs := by
  rcases List.mem_cons.mp h with eq | mem
  · exact List.mem_cons.mpr (Or.inl eq)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))

theorem cost_eq {a z xs ds} (h : Shortcut a z xs ds)
    (wc : Cell → Cell → Nat) (ws : Site → Site → Nat)
    (turn : ∀ u f v, .site u ∈ .site z :: xs → f ∈ xs → .site v ∈ .site z :: xs →
      Adj (.site u) f → Adj f (.site v) → (wc (.site u) f + wc f (.site v))%2 = ws u v%2)
    (stay : ∀ v, ws v v%2=0) :
    weight wc xs (.site z)%2 = weight ws (sources a ds) z%2 := by
  induction h with
  | nil a => rfl
  | @back a z f xs ds af fa h ih =>
    have start : (xs.headD (.site z))=.site a := by
      cases h with
      | nil => rfl
      | back | move => rfl
    have localEq := turn a f a (by simp) (by simp) (by simp) af fa
    have restEq := ih (fun u ff v hu hh hv => turn u ff v (widen hu) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh)) (widen hv))
    simp only [weight,List.headD_cons,start]
    rw [stay] at localEq
    omega
  | @move a z f d xs ds af fb h ih =>
    have start : (xs.headD (.site z))=.site (step d a) := by
      cases h with
      | nil => rfl
      | back | move => rfl
    have st := h.start_mem
    have localEq := turn a f (step d a) (by simp) (by simp) (widen st) af fb
    have restEq := ih (fun u ff v hu hh hv => turn u ff v (widen hu) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh)) (widen hv))
    have dest : (sources (step d a) ds).headD z = step d a := by
      rw [←h.finish_eq]
      exact sources_head _ _
    simp only [weight,sources,List.headD_cons,start,dest]
    omega

end Shortcut
end Trihex.Compression
