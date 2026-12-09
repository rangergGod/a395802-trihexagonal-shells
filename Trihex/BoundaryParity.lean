import Trihex.Crossing
import Trihex.FundamentalCycle

namespace Trihex.BoundaryParity

inductive Axis where
  | east | north | diagonal
  deriving DecidableEq

/-- The two sites of a unit lattice edge and the centers of its two incident faces. -/
structure Quad where
  a : Cell
  b : Cell
  u : Cell
  v : Cell

def quad (axis : Axis) (x y : Int) : Quad :=
  match axis with
  | .east => ⟨.site (x,y), .site (x+1,y), .up (x,y), .down (x,y-1)⟩
  | .north => ⟨.site (x,y), .site (x,y+1), .up (x,y), .down (x-1,y)⟩
  | .diagonal => ⟨.site (x+1,y), .site (x,y+1), .up (x,y), .down (x,y)⟩

/-- A face diagonal is admissible only when there is a common lattice site
    outside the hole, available for the subsequent geometric detour. -/
def Augmented (hs : List Cell) (a b : Cell) : Prop := Adj a b ∨ ∃ axis x y,
  let q := quad axis x y
  (a=q.a ∧ b=q.b) ∨ (a=q.b ∧ b=q.a) ∨
    ((q.a∉hs ∨ q.b∉hs) ∧ ((a=q.u ∧ b=q.v) ∨ (a=q.v ∧ b=q.u)))

def cost (o : Site) (c d : Cell) : Nat :=
  Crossing.weight (Crossing.query (.site o)) (Crossing.scaled (Crossing.center c))
    (Crossing.scaled (Crossing.center d))

theorem cost_symm (o : Site) (c d : Cell) : cost o c d = cost o d c :=
  Crossing.weight_symm .. 

private def triangle (w : Cell → Cell → Nat) (a b c : Cell) := w a b+w b c+w c a

private def offset (t p : Site) : Site := (t.1+p.1,t.2+p.2)

private theorem right_offset (t p a b : Site) :
    Crossing.right (offset t p) (offset t a) (offset t b) ↔ Crossing.right p a b := by
  have cancel (x y z : Int) : x+y-(x+z)=y-z := by omega
  simp only [Crossing.right,offset,cancel]
  omega

private theorem weight_offset (t p a b : Site) :
    Crossing.weight (offset t p) (offset t a) (offset t b) = Crossing.weight p a b := by
  simp only [Crossing.weight,right_offset]

private def move (x y : Int) : Cell → Cell
  | .site v => .site (x+v.1,y+v.2)
  | .up v => .up (x+v.1,y+v.2)
  | .down v => .down (x+v.1,y+v.2)

private theorem scaled_move (x y : Int) (c : Cell) :
    Crossing.scaled (Crossing.center (move x y c)) =
    offset (192*x,192*y) (Crossing.scaled (Crossing.center c)) := by
  cases c <;> rename_i v <;> obtain ⟨a,b⟩ := v <;>
    apply Prod.ext <;> simp only [Crossing.scaled,Crossing.center,move,offset] <;> omega

private theorem query_move (x y i j : Int) :
    Crossing.query (.site (x+i,y+j)) = offset (192*x,192*y) (Crossing.query (.site (i,j))) := by
  apply Prod.ext <;> simp only [Crossing.query, Crossing.center, offset] <;> omega

private theorem cost_move (x y i j : Int) (a b : Cell) :
    cost (x+i,y+j) (move x y a) (move x y b) = cost (i,j) a b := by
  simp only [cost,scaled_move,query_move,weight_offset]

private theorem triangle_move (x y i j : Int) (a b c : Cell) :
    triangle (cost (x+i,y+j)) (move x y a) (move x y b) (move x y c) =
      triangle (cost (i,j)) a b c := by simp only [triangle,cost_move]

private def moveQuad (x y : Int) (q : Quad) : Quad :=
  ⟨move x y q.a,move x y q.b,move x y q.u,move x y q.v⟩

private theorem quad_move (axis : Axis) (x y : Int) :
    quad axis x y = moveQuad x y (quad axis 0 0) := by
  cases axis <;> simp [quad,moveQuad,move] <;> grind

set_option maxHeartbeats 6000000 in
private theorem triangle_parity_zero (axis : Axis) (i j : Int) :
    let q := quad axis 0 0
    let w := cost (i,j)
    let hits := if axis=Axis.east ∧ i=0 ∧ j=0 then 1 else 0
    triangle w q.a q.b q.u % 2 = hits ∧ triangle w q.a q.b q.v % 2 = 0 ∧
    triangle w q.u q.v q.a % 2 = hits ∧ triangle w q.u q.v q.b % 2 = 0 := by
  cases axis <;> dsimp [quad,triangle,cost,Crossing.query,Crossing.scaled,Crossing.center,
    Crossing.weight,Crossing.right] <;>
    (try simp only [true_and, eq_self]) <;>
    repeat' first | omega | constructor | split

/-- Among the triangles in any fixed triangulation of the plane, exactly one
    contains the generic query immediately northeast of site o. -/
private theorem triangle_parity (axis : Axis) (x y : Int) (o : Site) :
    let q := quad axis x y
    let w := cost o
    let hits := if axis=Axis.east ∧ o=(x,y) then 1 else 0
    triangle w q.a q.b q.u % 2 = hits ∧ triangle w q.a q.b q.v % 2 = 0 ∧
    triangle w q.u q.v q.a % 2 = hits ∧ triangle w q.u q.v q.b % 2 = 0 := by
  obtain ⟨a,b⟩ := o
  let i := a-x
  let j := b-y
  have ax : a=x+i := by dsimp [i]; omega
  have by' : b=y+j := by dsimp [j]; omega
  have atOrigin : (a,b)=(x,y) ↔ i=0 ∧ j=0 := by simp only [Prod.mk.injEq]; dsimp [i,j]; omega
  rw [quad_move, ax, by']
  simp only [moveQuad,triangle_move]
  rw [←ax,←by']
  simp only [atOrigin]
  exact triangle_parity_zero axis i j

private def masked (hs : List Cell) (f : Cell → Nat) (w : Cell → Cell → Nat) (a b : Cell) : Nat :=
  if a∈hs ∨ b∈hs then w a b+f a+f b else 0

private def Good (hs ss : List Cell) (a b : Cell) : Prop :=
  Augmented hs a b ∧ (a∈hs → b∈hs ∨ b∈ss) ∧ (b∈hs → a∈hs ∨ a∈ss)

private def Preserves (hs ss : List Cell) (f : Cell → Nat) (w : Cell → Cell → Nat) : Prop :=
  ∀ a∈ss, ∀ b∈ss, Augmented hs a b → (f a+w a b)%2 = f b%2

private theorem masked_pair {hs ss : List Cell} {f w} (pr : Preserves hs ss f w)
    {a b : Cell} (ha : a∈hs ∨ a∈ss) (hb : b∈hs ∨ b∈ss) (g : Augmented hs a b) :
    masked hs f w a b % 2 = (w a b+f a+f b)%2 := by
  unfold masked
  split
  · rfl
  · rename_i h
    have ah : a∈ss := ha.resolve_left (fun mem => h (Or.inl mem))
    have bh : b∈ss := hb.resolve_left (fun mem => h (Or.inr mem))
    have p := pr a ah b bh g
    omega

private theorem masked_triangle {hs ss : List Cell} {f w} (pr : Preserves hs ss f w)
    {a b c : Cell} (ab : Good hs ss a b) (bc : Good hs ss b c) (ca : Good hs ss c a) :
    triangle (masked hs f w) a b c % 2 =
      if a∈hs ∨ b∈hs ∨ c∈hs then triangle w a b c %2 else 0 := by
  split
  · rename_i h
    have ha : a∈hs ∨ a∈ss := by rcases h with m|m|m; exact Or.inl m; exact ab.2.2 m; exact ca.2.1 m
    have hb : b∈hs ∨ b∈ss := by rcases h with m|m|m; exact ab.2.1 m; exact Or.inl m; exact bc.2.2 m
    have hc : c∈hs ∨ c∈ss := by rcases h with m|m|m; exact ca.2.2 m; exact bc.2.1 m; exact Or.inl m
    have m₁ := masked_pair pr ha hb ab.1
    have m₂ := masked_pair pr hb hc bc.1
    have m₃ := masked_pair pr hc ha ca.1
    unfold triangle
    omega
  · rename_i h
    have ha : a∉hs := fun m => h (Or.inl m)
    have hb : b∉hs := fun m => h (Or.inr (Or.inl m))
    have hc : c∉hs := fun m => h (Or.inr (Or.inr m))
    simp [triangle,masked,ha,hb,hc]

private theorem good_adj {hs ss : List Cell} (enc : IsEnclosure (regionOf hs) (regionOf ss))
    {a b : Cell} (adj : Adj a b) : Good hs ss a b := by
  refine ⟨Or.inl adj, ?_, ?_⟩
  · intro ha; by_cases hb : b∈hs
    · exact Or.inl hb
    · exact Or.inr (enc.surrounds a b ha adj hb)
  · intro hb; by_cases ha : a∈hs
    · exact Or.inl ha
    · exact Or.inr (enc.surrounds b a hb (adj_symm adj) ha)

private theorem incidence (axis : Axis) (x y : Int) :
    let q := quad axis x y
    Adj q.a q.u ∧ Adj q.b q.u ∧ Adj q.a q.v ∧ Adj q.b q.v := by
  cases axis <;> simp [quad, Adj, upCorner, downCorner] <;> omega

private def perimeterCost (w : Cell → Cell → Nat) (q : Quad) :=
  w q.a q.u+w q.b q.u+w q.a q.v+w q.b q.v

private theorem quad_parity {hs ss : List Cell} (enc : IsEnclosure (regionOf hs) (regionOf ss))
    {o : Site} (ho : Cell.site o∈hs) (f : Cell → Nat) (pr : Preserves hs ss f (cost o))
    (axis : Axis) (x y : Int) :
    perimeterCost (masked hs f (cost o)) (quad axis x y) %2 =
      if axis=Axis.east ∧ o=(x,y) then 1 else 0 := by
  let q := quad axis x y
  let w := cost o
  let m := masked hs f w
  have ms (a b : Cell) : m a b=m b a := by
    dsimp [m, masked]
    have sw : w a b = w b a := cost_symm o a b
    split <;> split <;> first | omega | grind
  have inc := incidence axis x y
  change Adj q.a q.u ∧ Adj q.b q.u ∧ Adj q.a q.v ∧ Adj q.b q.v at inc
  obtain ⟨au,bu,av,bv⟩ := inc
  have raw := triangle_parity axis x y o
  let hits := if axis=Axis.east ∧ o=(x,y) then 1 else 0
  change triangle w q.a q.b q.u % 2 = hits ∧ triangle w q.a q.b q.v % 2 = 0 ∧
    triangle w q.u q.v q.a % 2 = hits ∧ triangle w q.u q.v q.b % 2 = 0 at raw
  have point : hits≠0 → q.a∈hs := by
    intro hz
    by_cases h : axis=Axis.east ∧ o=(x,y)
    · obtain ⟨rfl,rfl⟩ := h
      exact ho
    · simp [hits,h] at hz
  rcases raw with ⟨ru,rv,ra,rb⟩
  change perimeterCost m q %2 = hits
  by_cases faceDiagonal : (q.a∈hs ∨ q.b∈hs) ∧ (q.a∉hs ∨ q.b∉hs)
  · have insideU : q.u∈hs ∨ q.u∈ss := by
      rcases faceDiagonal.1 with h|h
      · exact (good_adj enc au).2.1 h
      · exact (good_adj enc bu).2.1 h
    have insideV : q.v∈hs ∨ q.v∈ss := by
      rcases faceDiagonal.1 with h|h
      · exact (good_adj enc av).2.1 h
      · exact (good_adj enc bv).2.1 h
    have guv : Good hs ss q.u q.v :=
      ⟨Or.inr ⟨axis,x,y, Or.inr (Or.inr ⟨faceDiagonal.2,Or.inl ⟨rfl,rfl⟩⟩)⟩,
        fun _ => insideV,fun _ => insideU⟩
    have ta := masked_triangle pr guv (good_adj enc (adj_symm av)) (good_adj enc au)
    have tb := masked_triangle pr guv (good_adj enc (adj_symm bv)) (good_adj enc bu)
    change triangle m q.u q.v q.a %2 = _ at ta
    change triangle m q.u q.v q.b %2 = _ at tb
    rw [ra] at ta
    rw [rb] at tb
    have am : triangle m q.u q.v q.a %2=hits := by
      split at ta
      · exact ta
      · rename_i hzero
        have nul : hits=0 := Classical.byContradiction (fun h => hzero (Or.inr (Or.inr (point h))))
        rwa [nul]
    have bm : triangle m q.u q.v q.b %2=0 := by split at tb <;> exact tb
    unfold triangle at am bm
    rw [ms q.v q.a] at am
    rw [ms q.v q.b] at bm
    unfold perimeterCost
    omega
  · have gab : Good hs ss q.a q.b :=
      ⟨Or.inr ⟨axis,x,y,Or.inl ⟨rfl,rfl⟩⟩,
        fun h => Or.inl (Classical.byContradiction (fun hm => faceDiagonal ⟨Or.inl h,Or.inr hm⟩)),
        fun h => Or.inl (Classical.byContradiction (fun hm => faceDiagonal ⟨Or.inr h,Or.inl hm⟩))⟩
    have ta := masked_triangle pr gab (good_adj enc bu) (good_adj enc (adj_symm au))
    have tb := masked_triangle pr gab (good_adj enc bv) (good_adj enc (adj_symm av))
    change triangle m q.a q.b q.u %2 = _ at ta
    change triangle m q.a q.b q.v %2 = _ at tb
    rw [ru] at ta
    rw [rv] at tb
    have am : triangle m q.a q.b q.u %2=hits := by
      split at ta
      · exact ta
      · rename_i hzero
        have nul : hits=0 := Classical.byContradiction (fun h => hzero (Or.inl (point h)))
        rwa [nul]
    have bm : triangle m q.a q.b q.v %2=0 := by split at tb <;> exact tb
    unfold triangle at am bm
    rw [ms q.u q.a] at am
    rw [ms q.v q.a] at bm
    unfold perimeterCost
    omega

/-- Sum over the consecutive integers lo, ..., lo+n-1. -/
private def total (f : Int → Nat) (lo : Int) : Nat → Nat
  | 0 => 0
  | n+1 => total f lo n + f (lo+n)

private theorem total_add (f g : Int → Nat) (lo : Int) (n : Nat) :
    total (fun i => f i+g i) lo n = total f lo n + total g lo n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem total_congr_mod {f g : Int → Nat} (h : ∀ i, f i%2=g i%2)
    (lo : Int) (n : Nat) : total f lo n%2 = total g lo n%2 := by
  induction n with
  | zero => rfl
  | succ n ih => have hh := h (lo+n); simp only [total]; omega

private theorem total_shift (f : Int → Nat) (lo : Int) (n : Nat) :
    total (fun i => f (i-1)) lo n + f (lo+n-1) = total f lo n + f (lo-1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have eq : lo+(n+1:Nat)-1 = lo+n := by omega
    simp only [total,eq]
    omega

private theorem total_delta (q lo : Int) (n : Nat) :
    total (fun i => if i=q then 1 else 0) lo n = if lo≤q ∧ q<lo+n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,ih,Int.natCast_add,Int.natCast_one]
    split <;> split <;> split <;> omega

private theorem total_zero {f : Int → Nat} (h : ∀ i, f i=0) (lo : Int) (n : Nat) :
    total f lo n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,h,ih]

/-- Cancellation on the boundary of a finite square, expressed using only
    integer-indexed sums and explicitly checked endpoint conditions. -/
private theorem no_single_source (F G : Int → Int → Nat) (ox oy lo : Int) (n : Nat)
    (ox_in : lo≤ox ∧ ox<lo+n) (oy_in : lo≤oy ∧ oy<lo+n)
    (boundF : ∀ j, F (lo-1) j=0 ∧ F (lo+n-1) j=0)
    (boundG : ∀ i, G i (lo-1)=0 ∧ G i (lo+n-1)=0)
    (source : ∀ i j, (F i j + F (i-1) j + G i j + G i (j-1))%2 =
      if i=ox ∧ j=oy then 1 else 0) : False := by
  let g (j : Int) := total (fun i => G i j) lo n
  have row (j : Int) : (g j+g (j-1))%2=(if j=oy then 1 else 0) := by
    have h := total_congr_mod (f := fun i => F i j + F (i-1) j + G i j + G i (j-1))
      (g := fun i => if i=ox ∧ j=oy then 1 else 0) (fun i => by
        rw [source]; dsimp only; split <;> decide) lo n
    simp only [total_add] at h
    have bd := total_shift (fun i => F i j) lo n
    simp only [(boundF j).1,(boundF j).2,Nat.add_zero] at bd
    dsimp [g]
    by_cases hj : j=oy
    · simp only [hj,eq_self,and_true,if_true,total_delta,ox_in] at *
      omega
    · simp only [hj,and_false,if_false] at h ⊢
      have zz := total_zero (f := fun _ => (0:Nat)) (fun _ => rfl) lo n
      omega
  have h := total_congr_mod (f := fun j => g j + g (j-1)) (g := fun j => if j=oy then 1 else 0)
    (fun j => by rw [row]; dsimp only; split <;> decide) lo n
  rw [total_add,total_delta,if_pos oy_in] at h
  have bd := total_shift g lo n
  have b₁ := total_zero (fun i => (boundG i).1) lo n
  have b₂ := total_zero (fun i => (boundG i).2) lo n
  change g (lo-1)=0 at b₁
  change g (lo+n-1)=0 at b₂
  omega

private def anchor : Cell → Site
  | .site a | .up a | .down a => a

private theorem bounded (hs : List Cell) :
    ∃ B : Int, 0 ≤ B ∧ ∀ c∈hs, -B≤(anchor c).1 ∧ (anchor c).1≤B ∧
      -B≤(anchor c).2 ∧ (anchor c).2≤B := by
  induction hs with
  | nil => exact ⟨0,by decide,by simp⟩
  | cons a tail ih =>
    obtain ⟨B,pos,bounds⟩ := ih
    let M := max B (max (anchor a).1 (max (-(anchor a).1) (max (anchor a).2 (-(anchor a).2))))
    refine ⟨M, by dsimp [M]; omega,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|ht
    · dsimp [M]; omega
    · have := bounds c ht
      dsimp [M]; omega

/-- There is no globally consistent crossing parity potential on an enclosing
    shell, even when the potential may choose arbitrary values off that shell. -/
theorem violates_potential {hs ss : List Cell} (enc : IsEnclosure (regionOf hs) (regionOf ss))
    {o : Site} (ho : Cell.site o∈hs) (f : Cell → Nat) :
    ∃ a∈ss, ∃ b∈ss, Augmented hs a b ∧ (f a+cost o a b)%2 ≠ f b%2 := by
  apply Classical.byContradiction
  intro h
  have pr : Preserves hs ss f (cost o) := by
    intro a ha b hb adj
    exact Classical.byContradiction (fun hz => h ⟨a,ha,b,hb,adj,hz⟩)
  let m := masked hs f (cost o)
  let F (i j : Int) := m (.site (i+1,j)) (.down (i,j)) + m (.site (i+1,j+1)) (.down (i,j))
  let G (i j : Int) := m (.site (i,j+1)) (.down (i,j)) + m (.site (i+1,j+1)) (.down (i,j))
  have source (i j : Int) : (F i j + F (i-1) j + G i j + G i (j-1))%2 =
        if i=o.1 ∧ j=o.2 then 1 else 0 := by
    have e := quad_parity enc ho f pr Axis.east i j
    have n := quad_parity enc ho f pr Axis.north i j
    have d := quad_parity enc ho f pr Axis.diagonal i j
    change perimeterCost m (quad .east i j)%2 = _ at e
    change perimeterCost m (quad .north i j)%2 = _ at n
    change perimeterCost m (quad .diagonal i j)%2 = _ at d
    simp only [quad,perimeterCost,reduceCtorEq,false_and,if_false,eq_self,true_and] at e n d
    have e1 : i-1+1=i := by omega
    have e2 : j-1+1=j := by omega
    dsimp [F,G]
    rw [e1,e2]
    by_cases oh : i=o.1 ∧ j=o.2
    · have he : o=(i,j) := Prod.ext oh.1.symm oh.2.symm
      simp only [he,eq_self,if_true] at e
      rw [if_pos oh]
      omega
    · have he : o≠(i,j) := fun he => oh ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
      rw [if_neg he] at e
      rw [if_neg oh]
      omega
  obtain ⟨B,pos,bd⟩ := bounded hs
  let lo := -B-3
  let n := (2*B+7).toNat
  have size : (n:Int)=2*B+7 := by dsimp [n]; omega
  have o_in := bd _ ho
  change -B≤o.1 ∧ o.1≤B ∧ -B≤o.2 ∧ o.2≤B at o_in
  have out (c : Cell) (e : (anchor c).1 < -B ∨ B < (anchor c).1 ∨
      (anchor c).2 < -B ∨ B < (anchor c).2) : c∉hs := by
    intro h
    have := bd c h
    omega
  have zero_x (i j : Int) (far : i+1 < -B ∨ B<i) : F i j=0 := by
    have h₁ := out (.site (i+1,j)) (by dsimp [anchor]; omega)
    have h₂ := out (.site (i+1,j+1)) (by dsimp [anchor]; omega)
    have h₃ := out (.down (i,j)) (by dsimp [anchor]; omega)
    simp [F,m,masked,h₁,h₂,h₃]
  have zero_y (i j : Int) (far : j+1 < -B ∨ B<j) : G i j=0 := by
    have h₁ := out (.site (i,j+1)) (by dsimp [anchor]; omega)
    have h₂ := out (.site (i+1,j+1)) (by dsimp [anchor]; omega)
    have h₃ := out (.down (i,j)) (by dsimp [anchor]; omega)
    simp [G,m,masked,h₁,h₂,h₃]
  exact no_single_source F G o.1 o.2 lo n (by dsimp [lo]; omega) (by dsimp [lo]; omega)
    (fun j => ⟨zero_x _ j (by dsimp [lo]; omega),zero_x _ j (by dsimp [lo]; omega)⟩)
    (fun i => ⟨zero_y i _ (by dsimp [lo]; omega),zero_y i _ (by dsimp [lo]; omega)⟩) source

private def Patch (hs : List Cell) (o : Site) (a b : Cell) : Prop :=
  ∃ mid : Cell, (Adj a b ∨ Adj a mid ∧ Adj mid b) ∧
    (∀ v, mid=.site v → Cell.site v∉hs) ∧ mid ≠ .site o ∧
    (¬Adj a b → cost o a b%2=(cost o a mid+cost o mid b)%2)

private theorem patch_reverse {hs o a b} (p : Patch hs o a b) : Patch hs o b a := by
  obtain ⟨mid,edge,safe,ne,parity⟩ := p
  refine ⟨mid,?_,safe,ne,?_⟩
  · rcases edge with h|⟨h₁,h₂⟩
    · exact Or.inl (adj_symm h)
    · exact Or.inr ⟨adj_symm h₂,adj_symm h₁⟩
  · intro hab
    rw [cost_symm o b a, cost_symm o b mid, cost_symm o mid a, Nat.add_comm]
    exact parity (fun adj => hab (adj_symm adj))

/-- Replace a possible diagonal by two ordinary incidences. The intermediate cell
    is never a hole site. The ray crossing at the chosen hole site is preserved
    modulo two. -/
theorem augmented_patch {hs ss : List Cell} (enc : IsEnclosure (regionOf hs) (regionOf ss))
    {o : Site} (ho : Cell.site o∈hs) {a b : Cell} (ha : a∈ss) (_hb : b∈ss)
    (edge : Augmented hs a b) :
    ∃ mid : Cell, (Adj a b ∨ Adj a mid ∧ Adj mid b) ∧
      (∀ v, mid=.site v → Cell.site v∉hs) ∧ mid ≠ .site o ∧
      (¬Adj a b → cost o a b%2=(cost o a mid+cost o mid b)%2) := by
  change Patch hs o a b
  rcases edge with habitual|⟨axis,x,y,diagonal⟩
  · refine ⟨a,Or.inl habitual,?_,?_,fun contra => False.elim (contra habitual)⟩
    · rintro v rfl mem
      exact enc.disjoint _ mem ha
    · rintro rfl
      exact enc.disjoint _ ho ha
  let q := quad axis x y
  have detour (a b mid : Cell) (e₁ : Adj a mid) (e₂ : Adj mid b)
      (safe : ∀ v, mid = .site v → Cell.site v∉hs)
      (even : triangle (cost o) a b mid %2 = 0) : Patch hs o a b := by
    refine ⟨mid,Or.inr ⟨e₁,e₂⟩,safe,fun eq => safe o eq ho,?_⟩
    intro _
    unfold triangle at even
    have sym := cost_symm o mid a
    have sym' := cost_symm o mid b
    omega
  obtain ⟨au,bu,av,bv⟩ := incidence axis x y
  have par := triangle_parity axis x y o
  have ssPatch : Patch hs o q.a q.b := by
    apply detour _ _ q.v av (adj_symm bv) _ par.2.1
    cases axis <;> simp [q,quad]
  have ffPatch (safe : q.a∉hs ∨ q.b∉hs) : Patch hs o q.u q.v := by
    rcases safe with safe|safe
    · apply detour _ _ q.a (adj_symm au) av
      · intro v e; rwa [←e]
      · rw [par.2.2.1]
        split
        · rename_i h
          obtain ⟨rfl,rfl⟩ := h
          exact False.elim (safe ho)
        · rfl
    · apply detour _ _ q.b (adj_symm bu) bv _ par.2.2.2
      intro v e; rwa [←e]
  rcases diagonal with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨outside,dirs⟩
  · exact ssPatch
  · exact patch_reverse ssPatch
  · rcases dirs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ffPatch outside
    · exact patch_reverse (ffPatch outside)

end Trihex.BoundaryParity
