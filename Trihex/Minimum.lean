import Trihex.Results
import Trihex.BoundaryParity
import Trihex.Repair
import Trihex.RayTransport
import Trihex.TurnParity

namespace Trihex

open BoundaryParity

/-- Assemble the finite shell cycle, its repair, and the parity calculation.
The argument about the extra edge is local to its single lattice quadrilateral. -/
private theorem separator_from_patch {hs ss : List Cell}
    (enc : IsEnclosure (regionOf hs) (regionOf ss)) (o : Site) (ho : Cell.site o ∈ hs)
    (patch : ∀ a∈ss, ∀ b∈ss, Augmented hs a b → ∃ mid : Cell,
      (Adj a b ∨ Adj a mid ∧ Adj mid b) ∧ (∀ v, mid=.site v → Cell.site v∉hs) ∧
      mid ≠ .site o ∧ (¬Adj a b → cost o a b%2=(cost o a mid+cost o mid b)%2)) :
    ∃ (base : Site) (ds : List Lower.Direction),
      (Lower.project Lower.dx ds).net=0 ∧ (Lower.project Lower.dy ds).net=0 ∧
      (∀ c ∈ hs, WalkStrip.strictlyInside base ds c) ∧ ds.length ≤ (ss.length+1)/2 := by
  obtain ⟨a,ha,b,hb,edge,xs,z,cycle,shell,bound⟩ :=
    FundamentalCycle.shell_cycle_of_violation enc.shell_connected (Augmented hs)
      (cost o) (cost_symm o) (violates_potential enc ho)
  obtain ⟨mid,valid,safe,notOrigin,parity⟩ := patch a ha b hb edge
  obtain ⟨base,ds,closed,short,beginSite,visited,project⟩ :=
    Compression.project_cycle a b mid z xs cycle.simple cycle.nonempty cycle.closed cycle.edges valid
  have notReference (c : Cell) (mem : c∈mid::xs) : Cell.site o ≠ c := by
    rcases List.mem_cons.mp mem with rfl|hx
    · exact Ne.symm notOrigin
    · rintro rfl
      exact enc.disjoint _ ho (shell hx)
  have costEq := project (cost o) (Crossing.siteWeight (.site o)) parity
    (fun u f v hu hf hv adj1 adj2 => TurnParity.turn (.site o) f u v
      (notReference _ hu) (notReference _ hf) (notReference _ hv) adj1 adj2)
    (fun v => TurnParity.stay (.site o) v)
  have odd : Crossing.winding base ds (.site o)=1 := costEq.symm.trans cycle.odd
  have avoids (v : Site) (hv : Crossing.Visited base ds v) : ¬regionOf hs (.site v) := by
    have inList : Cell.site v ∈ mid::xs := by
      rcases hv with mem|rfl
      · exact visited v mem
      · rwa [closed]
    rcases List.mem_cons.mp inList with h|h
    · exact safe v h.symm
    · exact fun bad => enc.disjoint _ bad (shell h)
  have all := Crossing.region_strictlyInside enc.hole_connected base ds closed avoids ho odd
  have ret := Compression.finish_net base ds
  rw [closed] at ret
  have x := congrArg Prod.fst ret
  have y := congrArg Prod.snd ret
  dsimp only at x y
  exact ⟨base,ds,by omega,by omega,all,by omega⟩

/-- Every enclosure in the required range supplies the short, strictly
enclosing axial walk. This includes the case where the compressed walk repeats sites. -/
theorem short_separating_walk : ShortSeparatingWalk := by
  intro hs ss nd _ large enc
  have site : ∃ o, Cell.site o∈hs := by
    apply Classical.byContradiction
    intro none
    have tiny := Containment.Strip.length_le_one_without_sites nd enc.hole_connected
      (fun v hv => none ⟨v,hv⟩)
    omega
  obtain ⟨o,ho⟩ := site
  exact separator_from_patch enc o ho
    (fun _ ha _ hb edge => augmented_patch enc ho ha hb edge)

/-- The minimum number of cells in a connected enclosing shell of a connected
n-cell hole in the infinite trihexagonal tiling, for every positive n. -/
theorem minimum_all {n : Nat} (hn : 0<n) : IsMinimum n (closedValue n) :=
  minimum_of_short_walk short_separating_walk hn

/-- The same minimum written with the integer ceiling square root and the
two explicit arithmetic corrections. -/
theorem minimum_formula {n : Nat} (hn : 9≤n) :
    IsMinimum n (2*ceilSqrt (4*n)+1 + (if squareCorrection n then 2 else 0)
      - (if hexCorrection n then 2 else 0)) := by
  rw [←closedValue_rare hn]
  exact minimum_all (by omega)

end Trihex
