import Trihex.Lower
import Trihex.SingleLower
import Trihex.Arithmetic

namespace Trihex.Containment

/-- A translated intersection of three pairs of lattice half planes. The cut bounds
    ensure that each of the specified coordinate extrema is attained. -/
structure Strip where
  origin : Site
  u : Nat
  v : Nat
  d : Nat
  e : Nat
  hu : 0 < u
  hv : 0 < v
  hdu : d ≤ u
  hdv : d ≤ v
  heu : e ≤ u
  hev : e ≤ v
  hwidth : d+e < u+v

namespace Strip

def perimeter (k : Strip) : Nat := 2*k.u+2*k.v-k.d-k.e

private theorem cast_perimeter (k : Strip) :
    (k.perimeter : Int) = 2*(k.u:Int)+2*(k.v:Int)-k.d-k.e := by
  have := k.hdu
  have := k.hev
  unfold perimeter
  omega

/-- Each lattice site or face barycenter must be in the strict open strip.
    Units are thirds of an axial lattice step. -/
def inside (k : Strip) (c : Cell) : Prop :=
  let (a, t) := match c with
    | .site a => (a, (0 : Int))
    | .up a => (a, 1)
    | .down a => (a, 2)
  let x := 3*(a.1-k.origin.1)+t
  let y := 3*(a.2-k.origin.2)+t
  0<x ∧ x<3*(k.u:Int) ∧ 0<y ∧ y<3*(k.v:Int) ∧
    3*(k.d:Int)<x+y ∧ x+y<3*((k.u:Int)+k.v-k.e)

def scan (mk : Nat → Cell) (l h : Nat) : Nat → List Cell
  | 0 => []
  | m+1 => if l ≤ m ∧ m < h then mk m :: scan mk l h m else scan mk l h m

private theorem scan_length (mk : Nat → Cell) (l h m : Nat) :
    (scan mk l h m).length = Lower.intervalCount l h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hh : l ≤ m ∧ m < h <;> simp [scan, Lower.intervalCount, hh, ih]

private theorem scan_mem (mk : Nat → Cell) (l h m i : Nat)
    (hi : i < m) (hl : l≤i) (hh : i<h) : mk i ∈ scan mk l h m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases eq : i=m
    · subst i
      simp [scan, hl, hh]
    · have hm := ih (by omega)
      unfold scan
      split <;> simp [hm]

def rows (row : Nat → List Cell) : Nat → List Cell
  | 0 => []
  | m+1 => row m ++ rows row m

private theorem rows_mem (row : Nat → List Cell) (m j : Nat) (hj : j<m)
    {a : Cell} (ha : a∈row j) : a∈rows row m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : j=m
    · subst j; exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (ih (by omega))

def sitesAt (k : Strip) (j : Nat) : List Cell :=
  scan (fun i => .site (k.origin.1+(i:Int)+1,k.origin.2+(j:Int)+1))
    (k.d-(j+1)) (k.u+k.v-k.e-(j+1+1)) (k.u-1)

def facesAt (k : Strip) (j : Nat) : List Cell :=
  scan (fun i => .up (k.origin.1+(i:Int),k.origin.2+(j:Int)))
    (k.d-j) (k.u+k.v-k.e-j) k.u ++
  scan (fun i => .down (k.origin.1+(i:Int),k.origin.2+(j:Int)))
    (k.d-(j+1)) (k.u+k.v-k.e-(j+1)) k.u

def sites (k : Strip) : List Cell := rows k.sitesAt (k.v-1)
def faces (k : Strip) : List Cell := rows k.facesAt k.v

private theorem sites_length_aux (k : Strip) (m : Nat) :
    (rows k.sitesAt m).length = Lower.siteRows k.u k.v k.d k.e m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rows, List.length_append, ih, Lower.siteRows, sitesAt, Lower.siteRow, scan_length]
    omega

private theorem faces_length_aux (k : Strip) (m : Nat) :
    (rows k.facesAt m).length = Lower.faceRows k.u k.v k.d k.e m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rows, List.length_append, ih, Lower.faceRows, facesAt, Lower.faceRow, scan_length]
    omega

theorem sites_length (k : Strip) :
    k.sites.length = Lower.siteRows k.u k.v k.d k.e (k.v-1) :=
  k.sites_length_aux _

theorem faces_length (k : Strip) :
    k.faces.length = Lower.faceRows k.u k.v k.d k.e k.v :=
  k.faces_length_aux _

theorem site_mem {k : Strip} {a : Site} (ha : k.inside (.site a)) :
    Cell.site a ∈ k.sites := by
  obtain ⟨x,y⟩ := a
  simp only [inside] at ha
  let i := (x-k.origin.1-1).toNat
  let j := (y-k.origin.2-1).toNat
  have ix : (i:Int)=x-k.origin.1-1 := by dsimp [i]; omega
  have jy : (j:Int)=y-k.origin.2-1 := by dsimp [j]; omega
  have eq : (k.origin.1+(i:Int)+1,k.origin.2+(j:Int)+1)=(x,y) :=
    Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [←eq]
  apply rows_mem _ _ j (by omega)
  exact scan_mem _ _ _ _ i (by omega) (by omega) (by omega)

theorem up_mem {k : Strip} {a : Site} (ha : k.inside (.up a)) :
    Cell.up a ∈ k.faces := by
  obtain ⟨x,y⟩ := a
  simp only [inside] at ha
  let i := (x-k.origin.1).toNat
  let j := (y-k.origin.2).toNat
  have ix : (i:Int)=x-k.origin.1 := by dsimp [i]; omega
  have jy : (j:Int)=y-k.origin.2 := by dsimp [j]; omega
  have eq : (k.origin.1+(i:Int),k.origin.2+(j:Int))=(x,y) :=
    Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [←eq]
  apply rows_mem _ _ j (by omega)
  apply List.mem_append_left
  exact scan_mem _ _ _ _ i (by omega) (by omega) (by omega)

theorem down_mem {k : Strip} {a : Site} (ha : k.inside (.down a)) :
    Cell.down a ∈ k.faces := by
  obtain ⟨x,y⟩ := a
  simp only [inside] at ha
  let i := (x-k.origin.1).toNat
  let j := (y-k.origin.2).toNat
  have ix : (i:Int)=x-k.origin.1 := by dsimp [i]; omega
  have jy : (j:Int)=y-k.origin.2 := by dsimp [j]; omega
  have eq : (k.origin.1+(i:Int),k.origin.2+(j:Int))=(x,y) :=
    Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [←eq]
  apply rows_mem _ _ j (by omega)
  apply List.mem_append_right
  exact scan_mem _ _ _ _ i (by omega) (by omega) (by omega)

/-- Counts every actual hole cell at its triangular-lattice coordinate. -/
theorem length_le_counts {k : Strip} {hs : List Cell} (nd : hs.Nodup)
    (hin : ∀ c ∈ hs, k.inside c) : hs.length ≤ k.sites.length + k.faces.length := by
  rw [←List.length_append]
  apply nodup_length_bound nd
  intro c hc
  cases c with
  | site a => exact List.mem_append_left _ (site_mem (hin _ hc))
  | up a => exact List.mem_append_right _ (up_mem (hin _ hc))
  | down a => exact List.mem_append_right _ (down_mem (hin _ hc))

def star (o : Site) : List Cell := [
  .site o, .up o, .up (o.1-1,o.2), .up (o.1,o.2-1),
  .down (o.1-1,o.2-1), .down (o.1-1,o.2), .down (o.1,o.2-1)]

theorem star_adj {o : Site} {c : Cell} (h : Adj (.site o) c) : c ∈ star o := by
  obtain ⟨x,y⟩ := o
  cases c <;> rename_i p <;> obtain ⟨a,b⟩ := p <;>
    simp_all [star, Adj, upCorner, downCorner, Prod.mk.injEq] <;> omega

private theorem no_site_path {P : Region} {a b : Cell} (p : Within P a b)
    (h : ∀ o, ¬P (.site o)) : a=b := by
  cases p with
  | refl _ => rfl
  | @snoc z _ q edge hc =>
    have hb := q.finish
    cases z <;> cases b <;> first | exact False.elim (h _ hb)
                                     | exact False.elim (h _ hc)
                                     | exact False.elim edge

theorem length_le_one_without_sites {hs : List Cell} (nd : hs.Nodup)
    (conn : Connected (regionOf hs)) (h : ∀ o, Cell.site o ∉ hs) : hs.length ≤ 1 := by
  cases hs with
  | nil => decide
  | cons c cs =>
    apply nodup_length_bound (ys := [c]) nd
    intro a ha
    have eq := no_site_path (conn c (by simp [regionOf]) a ha) h
    simp [eq]

private theorem star_of_unique_site {P : Region} {o : Site}
    (unique : ∀ w, P (.site w) → w=o) {c : Cell} (p : Within P (.site o) c) :
    c ∈ star o := by
  cases p with
  | refl _ => simp [star]
  | @snoc b c q edge hc =>
    have hb := q.finish
    cases c with
    | site w => rw [unique w hc]; simp [star]
    | up w | down w =>
      cases b with
      | site v => rw [unique v hb] at edge; exact star_adj edge
      | up _ | down _ => exact False.elim edge

private theorem eq_of_length_one {α : Type} {xs : List α} {a b : α}
    (h : xs.length≤1) (ha : a∈xs) (hb : b∈xs) : a=b := by
  cases xs with
  | nil => simp at ha
  | cons x tail =>
    cases tail with
    | nil => simp_all
    | cons _ _ => simp at h

/-- With at most one site, a connected hole fits in the seven cells consisting
    of that site and the six elementary triangles incident to it. -/
private theorem length_le_seven {k : Strip} {hs : List Cell} (nd : hs.Nodup)
    (conn : Connected (regionOf hs)) (hin : ∀ c ∈ hs, k.inside c)
    (h : k.sites.length≤1) : hs.length ≤ 7 := by
  by_cases hasSite : ∃ o, Cell.site o ∈ hs
  · obtain ⟨o,ho⟩ := hasSite
    have unique (w : Site) (hw : regionOf hs (.site w)) : w=o :=
      Cell.site.inj (eq_of_length_one h (site_mem (hin _ hw)) (site_mem (hin _ ho)))
    exact nodup_length_bound (ys := star o) nd
      (fun c hc => star_of_unique_site unique (conn _ ho c hc))
  · have small := length_le_one_without_sites nd conn (fun o ho => hasSite ⟨o,ho⟩)
    omega

private theorem small_strip_sites (k : Strip) (hp : k.perimeter≤7) :
    (k.perimeter≤5 → k.sites.length=0) ∧ k.sites.length ≤ 1 := by
  have hu := k.hu
  have hv := k.hv
  have hw := k.hwidth
  have hdu := k.hdu
  have hev := k.hev
  have p := k.cast_perimeter
  have ee := Lower.strip_euler k.u k.v k.d k.e k.hu k.hv k.hdu k.hdv k.heu k.hev k.hwidth
  have cf := Lower.count_strip_faces k.u k.v k.d k.e k.hdu k.hdv k.heu k.hev
  have aa := Lower.strip_area_bound (k.u:Int) (k.v:Int) ((k.u:Int)+k.v-k.d-k.e)
    k.d k.e (by omega)
  have eq : (k.u:Int)+k.v+((k.u:Int)+k.v-k.d-k.e) = k.perimeter := by omega
  rw [eq,←cf] at aa
  have sm := Lower.small_interior (k.perimeter:Int) (Lower.faceRows k.u k.v k.d k.e k.v)
    (Lower.siteRows k.u k.v k.d k.e (k.v-1)) (by omega) (by omega) aa (by omega)
  rw [sites_length]
  omega

/-- Full sharp capacity estimate for an arbitrary duplicate-free, connected set of
    actual tiling cells whose centers are inside this strip. -/
theorem length_le_capacity {k : Strip} {hs : List Cell} (nd : hs.Nodup)
    (conn : Connected (regionOf hs)) (hin : ∀ c ∈ hs, k.inside c) :
    hs.length ≤ capacity k.perimeter := by
  have bound := length_le_counts nd hin
  have pc := k.cast_perimeter
  by_cases hsml : k.perimeter ≤ 7
  · have hu := k.hu
    have hv := k.hv
    have hw := k.hwidth
    have low : ¬ k.perimeter < 3 := by omega
    have sm := k.small_strip_sites hsml
    by_cases hh : k.perimeter ≤ 5
    · simp only [capacity, if_neg low, if_pos hh]
      apply length_le_one_without_sites nd conn
      intro o ho
      have hzero := List.length_eq_zero_iff.mp (sm.1 hh)
      have mem := site_mem (hin _ ho)
      simp [hzero] at mem
    · simp only [capacity, if_neg low, if_neg hh, if_pos hsml]
      exact length_le_seven nd conn hin sm.2
  · rw [capacity_raw (by omega)]
    rw [sites_length,faces_length] at bound
    have raw := Lower.count_strip_capacity k.u k.v k.d k.e
      k.hu k.hv k.hdu k.hdv k.heu k.hev k.hwidth
    dsimp only at raw
    rw [←pc] at raw
    have prod := Nat.mul_le_mul_right k.perimeter (show 6 ≤ k.perimeter by omega)
    have castProd : ((k.perimeter*k.perimeter-6*k.perimeter:Nat):Int) =
        (k.perimeter:Int)*k.perimeter-6*(k.perimeter:Int) := by
      rw [Int.ofNat_sub prod]
      simp
    omega

end Strip

/-- Once an enclosure supplies a containing strip of half-budget perimeter,
    the claimed lower bound on its shell follows for every positive hole size. -/
theorem closedValue_le_of_containing_strip {hs ss : List Cell}
    (nd : hs.Nodup) (hn : 0<hs.length) (enc : IsEnclosure (regionOf hs) (regionOf ss))
    (k : Strip) (hin : ∀ c∈hs, k.inside c) (budget : k.perimeter ≤ (ss.length+1)/2) :
    closedValue hs.length ≤ ss.length :=
  (capacity_budget_iff hn).1
    (Nat.le_trans (k.length_le_capacity nd enc.hole_connected hin) (capacity_mono budget))

end Trihex.Containment
