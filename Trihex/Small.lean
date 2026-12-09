import Trihex.Single
import Trihex.HexSeven
import Trihex.Spokes
import Trihex.Sectors
import Trihex.Arithmetic

namespace Trihex

private theorem site_in_connected_hole {hs : List Cell} (nd : hs.Nodup)
    (big : 2 ≤ hs.length) (conn : Connected (regionOf hs)) :
    ∃ o, Cell.site o ∈ hs := by
  cases hs with
  | nil => simp at big
  | cons a hs =>
    cases hs with
    | nil => simp at big
    | cons b tail =>
      have ha : a ∈ a::b::tail := by simp
      have hb : b ∈ a::b::tail := by simp
      have hne : a ≠ b := by intro he; exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl he))
      have path := conn b hb a ha
      have neighbor {v w : Cell} {P : Region} (p : Within P w v) (ne : v ≠ w) :
          ∃ u, P u ∧ Adj v u := by
        cases p with
        | refl _ => contradiction
        | snoc p e _ => exact ⟨_,p.finish,adj_symm e⟩
      obtain ⟨c,hc,edge⟩ := neighbor path hne
      cases a with
      | site v => exact ⟨v,ha⟩
      | up v | down v =>
        cases c with
        | site w => exact ⟨w,hc⟩
        | up _ | down _ => exact False.elim edge

set_option maxHeartbeats 1800000 in
private theorem spoke_pair (o : Site) (i : Fin 12) (t : Nat) :
    (Sectors.label o (Spokes.face o i t) = i ∨
     Sectors.label o (Spokes.face o i t) = Circle.succ i) ∧
    (Sectors.label o (Spokes.vertex o i (t+1)) = i ∨
     Sectors.label o (Spokes.vertex o i (t+1)) = Circle.succ i) := by
  all_angles i <;> constructor <;>
    simp only [Spokes.face, Spokes.vertex, Spokes.atSite, Spokes.atUp, Spokes.atDown,
      Sectors.label, Sectors.angle] <;>
    repeat' first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; omega) | split

private theorem project_shell {hs ss : List Cell} (en : IsEnclosure (regionOf hs) (regionOf ss))
    {o : Site} (ho : Cell.site o ∈ hs) {x y : Cell} (path : Within (regionOf ss) x y) :
    Circle.Walk (· ∈ ss.map (Sectors.label o)) (Sectors.label o x) (Sectors.label o y) := by
  have away (v : Cell) (hv : regionOf ss v) : v ≠ Cell.site o := by
    rintro rfl
    exact en.disjoint _ ho hv
  induction path with
  | refl ha => exact .refl (List.mem_map.mpr ⟨_,ha,rfl⟩)
  | snoc p e hy ih =>
    exact .snoc ih (Sectors.near_of_adj (away _ p.finish) (away _ hy) e)
      (List.mem_map.mpr ⟨_,hy,rfl⟩)

/-- Any finite connected hole containing a hexagon needs at least eleven shell cells. -/
theorem hexagon_lower {hs ss : List Cell} (en : IsEnclosure (regionOf hs) (regionOf ss))
    (o : Site) (ho : Cell.site o ∈ hs) : 11 ≤ ss.length := by
  let labels := ss.map (Sectors.label o)
  have bound := Circle.cover_connected_length labels (by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact project_shell en ho (en.shell_connected _ hx _ hy)) (by
    intro i
    obtain ⟨t,hit⟩ := Spokes.meets_shell en o ho i
    obtain ⟨face,vertex⟩ := spoke_pair o i t
    rcases hit with hf | hv
    · exact face.elim (fun eq => Or.inl (List.mem_map.mpr ⟨_,hf,eq⟩))
          (fun eq => Or.inr (List.mem_map.mpr ⟨_,hf,eq⟩))
    · exact vertex.elim (fun eq => Or.inl (List.mem_map.mpr ⟨_,hv,eq⟩))
          (fun eq => Or.inr (List.mem_map.mpr ⟨_,hv,eq⟩)))
  simpa [labels] using bound

theorem eleven_lower {n s : Nat} (hn : 2 ≤ n) (realized : Feasible n s) : 11 ≤ s := by
  obtain ⟨hs,ss,hd,_,rfl,rfl,en⟩ := realized
  obtain ⟨o,ho⟩ := site_in_connected_hole hd hn en.hole_connected
  exact hexagon_lower en o ho

theorem minimum_two_through_seven {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 7) :
    IsMinimum n 11 :=
  ⟨HexSeven.feasible_eleven n lo hi, fun _ => eleven_lower lo⟩

theorem formula_through_seven {n : Nat} (lo : 1 ≤ n) (hi : n ≤ 7) :
    IsMinimum n (closedValue n) := by
  by_cases h : n=1
  · subst n; exact Single.minimum
  · have hn : 2 ≤ n := by omega
    have hval : closedValue n = 11 := by
      have hn0 : n ≠ 0 := by omega
      simp [closedValue,threshold,h,hn0,hi]
    rw [hval]
    exact minimum_two_through_seven hn hi

end Trihex
