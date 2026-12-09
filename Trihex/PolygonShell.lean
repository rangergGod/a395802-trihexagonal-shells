import Trihex.Upper
import Trihex.StripCount

namespace Trihex.PolygonShell

open StripTopology

def wallCell (B : Hexagon) : Region
  | .site (x,y) => B.closed x y ∧ ¬ B.strict x y
  | _ => False

/-- A chain of the p-1 used edges on a hexagon of perimeter p. -/
structure Chain (B : Hexagon) (m : Nat) where
  wall : Fin (m+1) → Cell
  inner : Fin m → Cell
  outer : Fin m → Cell
  wall_inj : ∀ i j, wall i = wall j → i=j
  inner_inj : ∀ i j, inner i = inner j → i=j
  outer_inj : ∀ i j, outer i = outer j → i=j
  walls : ∀ c, wallCell B c ↔ ∃ i, wall i=c
  inner_prop : ∀ i, B.filled (inner i) ∧ ¬ B.insideCore (inner i)
  outer_prop : ∀ i, B.unbounded (outer i) ∧ ¬ B.far (outer i)
  inner_left : ∀ i, Adj (wall i.castSucc) (inner i)
  inner_right : ∀ i, Adj (inner i) (wall i.succ)
  outer_left : ∀ i, Adj (wall i.castSucc) (outer i)
  outer_right : ∀ i, Adj (outer i) (wall i.succ)

private theorem exclusive (B : Hexagon) (c : Cell) :
    (B.filled c ∨ wallCell B c ∨ B.unbounded c) ∧
    ¬ (B.filled c ∧ wallCell B c) ∧ ¬ (B.unbounded c ∧ wallCell B c) ∧
    ¬ (B.filled c ∧ B.unbounded c) := by
  cases c with
  | site xy =>
    obtain ⟨x,y⟩ := xy
    have sub (h : B.strict x y) : B.closed x y := by
      simp only [Hexagon.strict,Hexagon.closed] at *; omega
    by_cases s : B.strict x y <;> by_cases h : B.closed x y <;>
      simp_all [Hexagon.filled,wallCell,Hexagon.unbounded]
  | up xy | down xy =>
    obtain ⟨x,y⟩ := xy
    by_cases a : B.closed x y <;> by_cases b : B.closed (x+1) y <;>
      by_cases c : B.closed x (y+1) <;> by_cases d : B.closed (x+1) (y+1) <;>
      simp [Hexagon.filled,wallCell,Hexagon.unbounded,a,b,c,d]

private theorem boundary_neighbor (B : Hexagon) {c d : Cell} (hf : B.filled c) (ha : Adj c d) :
    B.filled d ∨ wallCell B d := by
  cases c with
  | site xy | up xy | down xy =>
    obtain ⟨x,y⟩ := xy
    cases d with
    | site uv | up uv | down uv =>
      obtain ⟨u,v⟩ := uv
      simp only [Hexagon.filled,wallCell,Hexagon.strict,Hexagon.closed,
        Adj,upCorner,downCorner,Prod.mk.injEq] at * <;> omega

namespace Chain

variable {B : Hexagon} {m : Nat} (P : Chain B m)

private def bridge (k : Nat) (i : Fin m) : Cell :=
  if i.val < k then P.inner i else P.outer i

private def shell (k : Nat) : List Cell :=
  List.ofFn P.wall ++ List.ofFn (P.bridge k)

private theorem wall_mem (k : Nat) (i : Fin (m+1)) : P.wall i ∈ P.shell k :=
  List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

private theorem bridge_mem (k : Nat) (i : Fin m) : P.bridge k i ∈ P.shell k :=
  List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

private theorem near_left (k : Nat) (i : Fin m) : Adj (P.wall i.castSucc) (P.bridge k i) := by
  unfold bridge; split
  · exact P.inner_left i
  · exact P.outer_left i

private theorem near_right (k : Nat) (i : Fin m) : Adj (P.bridge k i) (P.wall i.succ) := by
  unfold bridge; split
  · exact P.inner_right i
  · exact P.outer_right i

private theorem wall_path (k : Nat) (j : Nat) (hj : j ≤ m) :
    Within (regionOf (P.shell k)) (P.wall 0) (P.wall ⟨j, by omega⟩) := by
  induction j with
  | zero => exact .refl (P.wall_mem k 0)
  | succ j ih =>
    let i : Fin m := ⟨j, by omega⟩
    have before : Within (regionOf (P.shell k)) (P.wall 0) (P.wall i.castSucc) :=
      ih (by omega)
    exact (before.snoc (P.near_left k i) (P.bridge_mem k i)).snoc (P.near_right k i) (P.wall_mem k i.succ)

private theorem shellConnected (k : Nat) : Connected (regionOf (P.shell k)) := by
  have reach (c : Cell) (hc : c ∈ P.shell k) : Within (regionOf (P.shell k)) (P.wall 0) c := by
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact P.wall_path k i.val (by omega)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact (P.wall_path k i.val (by omega)).snoc (P.near_left k i) (P.bridge_mem k i)
  exact fun x hx y hy => (reach x hx).reverse.trans (reach y hy)

private def cut (k : Nat) (hk : k ≤ m) : List Cell :=
  List.ofFn (fun i : Fin k => P.inner ⟨i.val, by omega⟩)

private theorem cut_iff (k : Nat) (hk : k ≤ m) (c : Cell) :
    c ∈ P.cut k hk ↔ ∃ i : Fin m, i.val < k ∧ P.inner i = c := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨⟨i.val, by omega⟩,i.isLt,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact List.mem_ofFn.mpr ⟨⟨i.val,hi⟩,rfl⟩

private theorem wall_prop (i : Fin (m+1)) : wallCell B (P.wall i) := (P.walls _).2 ⟨i,rfl⟩

private theorem nf_wall (i : Fin (m+1)) : ¬ B.filled (P.wall i) :=
  fun h => (exclusive B _).2.1 ⟨h,P.wall_prop i⟩
private theorem nu_wall (i : Fin (m+1)) : ¬ B.unbounded (P.wall i) :=
  fun h => (exclusive B _).2.2.1 ⟨h,P.wall_prop i⟩
private theorem nf_outer (i : Fin m) : ¬ B.filled (P.outer i) :=
  fun h => (exclusive B _).2.2.2 ⟨h,(P.outer_prop i).1⟩
private theorem nu_inner (i : Fin m) : ¬ B.unbounded (P.inner i) :=
  fun h => (exclusive B _).2.2.2 ⟨(P.inner_prop i).1,h⟩

private theorem shellNd (k : Nat) : (P.shell k).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨Bridges.Certificate.nodupIndexed _ P.wall_inj, Bridges.Certificate.nodupIndexed _ ?_, ?_⟩
  · intro i j h
    by_cases hi : i.val<k <;> by_cases hj : j.val<k <;> simp only [bridge,hi,hj,if_true,if_false] at h
    · exact P.inner_inj _ _ h
    · exact False.elim (P.nf_outer j (h ▸ (P.inner_prop i).1))
    · exact False.elim (P.nf_outer i (h.symm ▸ (P.inner_prop j).1))
    · exact P.outer_inj _ _ h
  · intro c hc d hd he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
    by_cases h : j.val<k <;> simp only [bridge,h,if_true,if_false] at he
    · exact P.nf_wall i (he.symm ▸ (P.inner_prop j).1)
    · exact P.nu_wall i (he.symm ▸ (P.outer_prop j).1)

private theorem filled_shell_iff_cut (k : Nat) (hk : k ≤ m) {c : Cell} (h : B.filled c) :
    c ∈ P.shell k ↔ c ∈ P.cut k hk := by
  rw [P.cut_iff]
  constructor
  · intro mem
    rcases List.mem_append.mp mem with hw | hb
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
      exact False.elim (P.nf_wall i h)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      by_cases hi : i.val<k
      · exact ⟨i,hi,by simp only [bridge,hi,if_true]⟩
      · exact False.elim (P.nf_outer i (by simpa only [bridge,hi,if_false] using h))
  · rintro ⟨i,hi,rfl⟩
    simpa only [bridge,hi,if_true] using P.bridge_mem k i

include P in
/-- Removing k boundary faces from the filled hole puts precisely k inward
bridges in its shell. Both hole and exterior use actual infinite-lattice paths. -/
theorem feasible_block (cs : List Cell) (nd : cs.Nodup) (spec : ∀ c, c∈cs ↔ B.filled c)
    (k : Nat) (hk : k ≤ m) : Feasible (cs.length-k) (2*m+1) := by
  let cut := P.cut k hk
  let hs := cs.filter (fun c => decide (c ∉ cut))
  have mem (c : Cell) : c ∈ hs ↔ B.filled c ∧ c ∉ cut := by simp [hs,spec]
  have cut_nd : cut.Nodup := by
    apply Bridges.Certificate.nodupIndexed
    intro i j eq
    exact Fin.ext (congrArg (fun z : Fin m => z.val) (P.inner_inj _ _ eq))
  have cut_fill (c : Cell) (hc : c ∈ cut) : B.filled c := by
    obtain ⟨i,_,rfl⟩ := (P.cut_iff k hk c).1 hc
    exact (P.inner_prop i).1
  have all_mem (c : Cell) : c ∈ hs++cut ↔ c ∈ cs := by
    rw [List.mem_append,mem,spec]
    by_cases h : c ∈ cut <;> simp [h]
    exact cut_fill c h
  have hs_nd : hs.Nodup := nd.filter _
  have all_nd : (hs++cut).Nodup :=
    List.nodup_append.mpr ⟨hs_nd,cut_nd,by
      rintro c hc d hd rfl
      exact ((mem c).1 hc).2 hd⟩
  have eqLen := Nat.le_antisymm (nodup_length_bound all_nd (fun c => (all_mem c).1))
      (nodup_length_bound nd (fun c => (all_mem c).2))
  have clen : cut.length=k := by simp [cut,Chain.cut]
  have hlen : hs.length=cs.length-k := by simp only [List.length_append] at eqLen; omega
  refine ⟨hs,P.shell k,hs_nd,P.shellNd k,hlen,by simp [shell]; omega,?_⟩
  constructor
  · intro c hc sh
    obtain ⟨hf,hn⟩ := (mem c).1 hc
    exact hn ((P.filled_shell_iff_cut k hk hf).1 sh)
  · apply B.inside_connected
    · intro c hc
      apply (mem c).2
      refine ⟨B.insideCore_filled c hc,?_⟩
      intro hit
      obtain ⟨i,_,rfl⟩ := (P.cut_iff k hk c).1 hit
      exact (P.inner_prop i).2 hc
    · exact fun c hc => ((mem c).1 hc).1
  · exact P.shellConnected k
  · intro c d hc adj hout
    rcases boundary_neighbor B ((mem c).1 hc).1 adj with hf | hw
    · apply (P.filled_shell_iff_cut k hk hf).2
      by_cases h : d∈cut
      · exact h
      · exact False.elim (hout ((mem d).2 ⟨hf,h⟩))
    · obtain ⟨i,rfl⟩ := (P.walls d).1 hw
      exact P.wall_mem k i
  · apply B.outside_connected
    · intro c hf
      have hu := B.far_unbounded c hf
      refine ⟨fun hh => (exclusive B _).2.2.2 ⟨((mem c).1 hh).1,hu⟩,?_⟩
      intro sh
      rcases List.mem_append.mp sh with w | b
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp w
        exact P.nu_wall i hu
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp b
        by_cases h : i.val<k
        · exact P.nu_inner i (by simpa only [bridge,h,if_true] using hu)
        · exact (P.outer_prop i).2 (by simpa only [bridge,h,if_false] using hf)
    · intro c ext
      rcases (exclusive B c).1 with hf | hw | hu
      · by_cases hit : c ∈ cut
        · exact False.elim (ext.2 ((P.filled_shell_iff_cut k hk hf).2 hit))
        · exact False.elim (ext.1 ((mem c).2 ⟨hf,hit⟩))
      · obtain ⟨i,rfl⟩ := (P.walls c).1 hw
        exact False.elim (ext.2 (P.wall_mem k i))
      · exact hu

end Chain

end Trihex.PolygonShell
