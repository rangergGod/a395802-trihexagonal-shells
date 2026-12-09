import Trihex.PolygonShell
import Trihex.EdgeFaces

/-! # The explicit boundary chain of every proper axial hexagon

The last cyclic edge is omitted. A triangle selected on either side of
a used edge has two wall neighbors and one tip away from the wall.
Consequently those two wall neighbors identify the edge index uniquely.
-/

namespace Trihex.StripTopology.Hexagon

variable (B : Hexagon)

private theorem site_inj (i j : Int) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ip : i < B.perimeter) (jp : j < B.perimeter) (h : B.boundarySite i = B.boundarySite j) :
    i=j := by
  have eq := congrArg (fun q : Site => B.boundaryIndex q.1 q.2) h
  simpa only [B.boundaryIndex_site _ hi ip,B.boundaryIndex_site _ hj jp] using eq

private theorem chain_facts {m : Nat} (hm : B.perimeter = (m:Int)+1) (i : Fin m) :
    EdgeFacts B (B.boundarySite i.val) (B.boundarySite ((i.val:Int)+1)) (B.bridgesAt i.val) := by
  have lt := i.isLt
  have next : B.boundaryNext i.val = (i.val:Int)+1 := by
    unfold boundaryNext
    rw [if_pos (by omega)]
  simpa only [next] using B.bridgesAt_spec i.val (by omega) (by omega)

private theorem endpoint {v x y tip : Site} (hv : B.onBoundary v) (ht : ¬B.onBoundary tip)
    (he : Cell.site v = .site x ∨ Cell.site v = .site y ∨ Cell.site v = .site tip) :
    v=x ∨ v=y := by
  simp only [Cell.site.injEq] at he
  rcases he with e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · exact False.elim (ht (e ▸ hv))

private theorem face_inj {m : Nat} (hm : B.perimeter = (m:Int)+1)
    (f : Fin m → Cell) (tip : Fin m → Site)
    (neighbor : ∀ (i : Fin m) c, Adj (f i) c ↔ c = .site (B.boundarySite i.val) ∨
      c = .site (B.boundarySite ((i.val:Int)+1)) ∨ c = .site (tip i))
    (off : ∀ i, ¬B.onBoundary (tip i))
    (i j : Fin m) (he : f i = f j) : i=j := by
  have hi := i.isLt
  have hj := j.isLt
  have h₁ := (neighbor i _).2 (Or.inl rfl)
  have h₂ := (neighbor i _).2 (Or.inr (Or.inl rfl))
  rw [he] at h₁ h₂
  have e₁ := B.endpoint (B.boundarySite_mem (i.val:Int) (by omega) (by omega))
    (off j) ((neighbor j _).1 h₁)
  have e₂ := B.endpoint (B.boundarySite_mem ((i.val:Int)+1) (by omega) (by omega))
    (off j) ((neighbor j _).1 h₂)
  have first : (i.val:Int)=j.val ∨ (i.val:Int)=j.val+1 :=
    e₁.imp (B.site_inj _ _ (by omega) (by omega) (by omega) (by omega))
      (B.site_inj _ _ (by omega) (by omega) (by omega) (by omega))
  have last : (i.val:Int)+1=j.val ∨ (i.val:Int)+1=j.val+1 :=
    e₂.imp (B.site_inj _ _ (by omega) (by omega) (by omega) (by omega))
      (B.site_inj _ _ (by omega) (by omega) (by omega) (by omega))
  apply Fin.ext
  omega

/-- The nonwrapping chain on all boundary sites of a proper strip. -/
def polygonChain {m : Nat} (hm : B.perimeter = (m:Int)+1) : PolygonShell.Chain B m where
  wall i := .site (B.boundarySite i.val)
  inner i := (B.bridgesAt i.val).inside
  outer i := (B.bridgesAt i.val).outside
  wall_inj i j h := by
    have hi := i.isLt
    have hj := j.isLt
    have e := B.site_inj (i.val:Int) j.val (by omega) (by omega) (by omega) (by omega)
      (Cell.site.inj h)
    apply Fin.ext
    omega
  inner_inj := B.face_inj hm _ (fun i => (B.bridgesAt i.val).innerTip)
    (fun i => (B.chain_facts hm i).inside_neighbors)
    (fun i h => h.2 (B.chain_facts hm i).tip_inside)
  outer_inj := B.face_inj hm _ (fun i => (B.bridgesAt i.val).outerTip)
    (fun i => (B.chain_facts hm i).outside_neighbors)
    (fun i h => (B.chain_facts hm i).tip_outside h.1)
  walls c := by
    cases c with
    | up v | down v => simp [PolygonShell.wallCell]
    | site v =>
      change B.onBoundary v ↔ _
      rw [B.mem_boundary_iff v]
      constructor
      · rintro ⟨i,h⟩
        have lt := i.isLt
        exact ⟨⟨i.val,by omega⟩,congrArg Cell.site h⟩
      · rintro ⟨i,h⟩
        have lt := i.isLt
        exact ⟨⟨i.val,by omega⟩,Cell.site.inj h⟩
  inner_prop i := ⟨(B.chain_facts hm i).inside_filled,(B.chain_facts hm i).inside_peripheral⟩
  outer_prop i := ⟨(B.chain_facts hm i).outside_unbounded,(B.chain_facts hm i).outside_peripheral⟩
  inner_left i := adj_symm (((B.chain_facts hm i).inside_neighbors _).2 (Or.inl rfl))
  inner_right i := ((B.chain_facts hm i).inside_neighbors _).2 (Or.inr (Or.inl (by simp)))
  outer_left i := adj_symm (((B.chain_facts hm i).outside_neighbors _).2 (Or.inl rfl))
  outer_right i := ((B.chain_facts hm i).outside_neighbors _).2 (Or.inr (Or.inl (by simp)))

end Trihex.StripTopology.Hexagon

namespace Trihex

def balanced_chain {p : Nat} (hp : 8 ≤ p) :
    PolygonShell.Chain ((Balanced.balanced p).shape (Balanced.balanced_valid (Or.inr hp))) (p-1) := by
  let s := Balanced.balanced p
  have hv : Balanced.Valid p s := Balanced.balanced_valid (Or.inr hp)
  apply StripTopology.Hexagon.polygonChain
  change 2*(s.u:Int)+2*(s.v:Int)-s.d-s.e = ((p-1:Nat):Int)+1
  have hw := hv.perimeter
  have hc := hv.cuts
  omega

end Trihex
