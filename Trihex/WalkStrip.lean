import Trihex.Containment

namespace Trihex.WalkStrip
open Lower

/-- Scaled axial coordinates relative to the lattice site at which the walk starts. -/
def relativeCenter (o : Site) (c : Cell) : Int × Int :=
  let (a, t) := match c with
    | .site a => (a, (0 : Int))
    | .up a => (a, 1)
    | .down a => (a, 2)
  (3*(a.1-o.1)+t, 3*(a.2-o.2)+t)

/-- Strict containment of a cell barycenter in the three projection ranges of
    a lattice walk. The integer barycenter coordinates use units of one third. -/
def strictlyInside (o : Site) (ds : List Direction) (c : Cell) : Prop :=
  let (x,y) := relativeCenter o c
  3*(project dx ds).lo < x ∧ x < 3*(project dx ds).hi ∧
  3*(project dy ds).lo < y ∧ y < 3*(project dy ds).hi ∧
  3*(project dz ds).lo < x+y ∧ x+y < 3*(project dz ds).hi

private theorem min_prefix (axis : Direction → Int) (ds : List Direction) :
    ∃ pre post, ds=pre++post ∧ (project axis pre).net=(project axis ds).lo := by
  induction ds with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons s ds ih =>
    by_cases h : 0 ≤ axis s + (project axis ds).lo
    · exact ⟨[],s::ds,rfl,by simp only [project]; omega⟩
    · obtain ⟨pre,post,eq,hl⟩ := ih
      refine ⟨s::pre,post,by rw [eq]; rfl,?_⟩
      simp only [project, hl]
      omega

private theorem max_prefix (axis : Direction → Int) (ds : List Direction) :
    ∃ pre post, ds=pre++post ∧ (project axis pre).net=(project axis ds).hi := by
  induction ds with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons s ds ih =>
    by_cases h : axis s + (project axis ds).hi ≤ 0
    · exact ⟨[],s::ds,rfl,by simp only [project]; omega⟩
    · obtain ⟨pre,post,eq,hl⟩ := ih
      refine ⟨s::pre,post,by rw [eq]; rfl,?_⟩
      simp only [project, hl]
      omega

private theorem axial_add (ds : List Direction) :
    (project dz ds).net=(project dx ds).net+(project dy ds).net := by
  induction ds with
  | nil => decide
  | cons s ds ih =>
    simp only [project, dz] at *
    omega

private theorem prefix_bounds {ds pre post : List Direction} (eq : ds=pre++post) :
    (project dx ds).lo ≤ (project dx pre).net ∧ (project dx pre).net ≤ (project dx ds).hi ∧
    (project dy ds).lo ≤ (project dy pre).net ∧ (project dy pre).net ≤ (project dy ds).hi ∧
    (project dz ds).lo ≤ (project dx pre).net+(project dy pre).net ∧
    (project dx pre).net+(project dy pre).net ≤ (project dz ds).hi := by
  subst ds
  have x := prefix_between dx pre post
  have y := prefix_between dy pre post
  have z := prefix_between dz pre post
  have a := axial_add pre
  omega

private theorem extrema (ds : List Direction) :
    let x := project dx ds
    let y := project dy ds
    let z := project dz ds
    x.lo+y.lo ≤ z.lo ∧ z.lo ≤ x.lo+y.hi ∧ z.lo ≤ x.hi+y.lo ∧
    x.hi+y.lo ≤ z.hi ∧ x.lo+y.hi ≤ z.hi ∧ z.hi ≤ x.hi+y.hi := by
  dsimp only
  obtain ⟨zl,_,ezl,hzl⟩ := min_prefix dz ds
  obtain ⟨yl,_,eyl,hyl⟩ := min_prefix dy ds
  obtain ⟨xl,_,exl,hxl⟩ := min_prefix dx ds
  obtain ⟨zh,_,ezh,hzh⟩ := max_prefix dz ds
  obtain ⟨yh,_,eyh,hyh⟩ := max_prefix dy ds
  obtain ⟨xh,_,exh,hxh⟩ := max_prefix dx ds
  have bzl := prefix_bounds ezl
  have byl := prefix_bounds eyl
  have bxl := prefix_bounds exl
  have bzh := prefix_bounds ezh
  have byh := prefix_bounds eyh
  have bxh := prefix_bounds exh
  rw [axial_add] at hzl hzh
  omega

/-- The three attained extrema determine valid integer corner cuts. Any nonempty
    hole with barycenters strictly between the three pairs of projection lines fits
    a translated strip whose perimeter is at most the length of the closed walk. -/
theorem of_closed_walk (o : Site) (ds : List Direction) {hs : List Cell}
    (nonempty : hs ≠ []) (hx : (project dx ds).net=0) (hy : (project dy ds).net=0)
    (hin : ∀ c∈hs, strictlyInside o ds c) :
    ∃ k : Containment.Strip, (∀ c∈hs, k.inside c) ∧ k.perimeter ≤ ds.length := by
  let x := project dx ds
  let y := project dy ds
  let z := project dz ds
  have ext := extrema ds
  change x.lo+y.lo ≤ z.lo ∧ z.lo ≤ x.lo+y.hi ∧ z.lo ≤ x.hi+y.lo ∧
    x.hi+y.lo ≤ z.hi ∧ x.lo+y.hi ≤ z.hi ∧ z.hi ≤ x.hi+y.hi at ext
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil hs nonempty
  have ain := hin a ha
  change 3*x.lo < (relativeCenter o a).1 ∧ (relativeCenter o a).1 < 3*x.hi ∧
    3*y.lo < (relativeCenter o a).2 ∧ (relativeCenter o a).2 < 3*y.hi ∧
    3*z.lo < (relativeCenter o a).1+(relativeCenter o a).2 ∧
    (relativeCenter o a).1+(relativeCenter o a).2 < 3*z.hi at ain
  let u := (x.hi-x.lo).toNat
  let v := (y.hi-y.lo).toNat
  let d := (z.lo-x.lo-y.lo).toNat
  let e := (x.hi+y.hi-z.hi).toNat
  have cu : (u:Int)=x.hi-x.lo := by dsimp [u]; omega
  have cv : (v:Int)=y.hi-y.lo := by dsimp [v]; omega
  have cd : (d:Int)=z.lo-x.lo-y.lo := by dsimp [d]; omega
  have ce : (e:Int)=x.hi+y.hi-z.hi := by dsimp [e]; omega
  let k : Containment.Strip := ⟨(o.1+x.lo,o.2+y.lo),u,v,d,e,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  refine ⟨k,?_,?_⟩
  · intro c hc
    have inside := hin c hc
    cases c <;> rename_i a <;> obtain ⟨a,b⟩ := a <;>
      simp only [strictlyInside, relativeCenter] at inside <;>
      simp only [Containment.Strip.inside, k] <;>
      dsimp only [x,y,z] at cu cv cd ce ⊢ <;> omega
  · have bound := closed_walk_width ds hx hy
    change x.hi-x.lo+(y.hi-y.lo)+(z.hi-z.lo) ≤ (ds.length:Int) at bound
    change 2*u+2*v-d-e ≤ ds.length
    omega

/-- Only construction of a short, strictly enclosing closed walk is required
    for this form of the lower-bound reduction. -/
theorem closedValue_le_of_walk {hs ss : List Cell} (nd : hs.Nodup) (hn : 0<hs.length)
    (enc : IsEnclosure (regionOf hs) (regionOf ss)) (o : Site) (ds : List Direction)
    (hx : (project dx ds).net=0) (hy : (project dy ds).net=0)
    (hin : ∀ c∈hs, strictlyInside o ds c) (budget : ds.length ≤ (ss.length+1)/2) :
    closedValue hs.length ≤ ss.length := by
  have nonempty : hs ≠ [] := by intro eq; simp [eq] at hn
  obtain ⟨k,hk,hp⟩ := of_closed_walk o ds nonempty hx hy hin
  exact Containment.closedValue_le_of_containing_strip nd hn enc k hk (Nat.le_trans hp budget)

end Trihex.WalkStrip
