import Trihex.Model
import Trihex.CycleExtraction

namespace Trihex.FundamentalCycle

open CycleExtraction
variable {α : Type}

/-- A path with explicitly recorded sources. Its final vertex is supplied separately. -/
structure Route (E : α → α → Prop) (allowed : List α) (a b : α) where
  sources : List α
  head : sources.headD b = a
  valid : Valid E sources b
  included : sources ⊆ allowed

namespace Route
variable {E F : α → α → Prop} {allowed : List α} {a b c : α}

def empty (E : α → α → Prop) (allowed : List α) (a : α) : Route E allowed a a :=
  ⟨[],rfl,trivial,by simp⟩

def edge (ha : a∈allowed) (h : E a b) : Route E allowed a b :=
  ⟨[a],rfl,⟨h,trivial⟩,by simpa using ha⟩

def join (p : Route E allowed a b) (q : Route E allowed b c) : Route E allowed a c where
  sources := p.sources ++ q.sources
  head := by
    have : (p.sources ++ q.sources).headD c = p.sources.headD (q.sources.headD c) := by
      cases p.sources <;> rfl
    rw [this,q.head,p.head]
  valid := (valid_append ..).2 ⟨by rw [q.head]; exact p.valid,q.valid⟩
  included := List.append_subset.mpr ⟨p.included,q.included⟩

def mono (p : Route E allowed a b) (lift : ∀ v u, E v u → F v u) : Route F allowed a b where
  sources := p.sources
  head := p.head
  valid := by
    have convert (xs : List α) (z : α) (h : Valid E xs z) : Valid F xs z := by
      induction xs with
      | nil => trivial
      | cons v xs ih => exact ⟨lift _ _ h.1,ih h.2⟩
    exact convert _ _ p.valid
  included := p.included

def cost (w : α → α → Nat) (p : Route E allowed a b) := weight w p.sources b

theorem cost_join (w : α → α → Nat) (p : Route E allowed a b) (q : Route E allowed b c) :
    (p.join q).cost w = p.cost w + q.cost w := by
  simp only [cost, join, weight_append, q.head]

end Route

/-- Outward and return paths based at o carrying equal crossing weight. -/
structure RoundRoutes (E : α → α → Prop) (w : α → α → Nat) (allowed : List α) (o v : α) where
  go : Route E allowed o v
  back : Route E allowed v o
  same : back.cost w = go.cost w

private theorem parity_along (f : α → Nat) (w : α → α → Nat) (xs : List α) (z : α)
    (h : Valid (fun a b => (f a + w a b)%2 = f b % 2) xs z) :
    (f (xs.headD z) + weight w xs z)%2 = f z % 2 := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih =>
    have edge := h.1
    have step := ih h.2
    simp only [List.headD_cons, weight]
    omega

private theorem head_mem {xs allowed : List α} {z : α} (h : xs ⊆ allowed) (hz : z∈allowed) :
    xs.headD z ∈ allowed := by
  cases xs with
  | nil => exact hz
  | cons a _ => exact h (by simp)

/-- An odd closed walk contains an edge that violates any prescribed vertex
    parity potential. Both endpoints of that edge belong to the allowed set. -/
private theorem bad_edge (G : α → α → Prop) (f : α → Nat) (w : α → α → Nat)
    (xs allowed : List α) (z : α) (hz : z∈allowed) (sub : xs⊆allowed)
    (path : Valid G xs z) (closed : xs.headD z = z) (odd : weight w xs z % 2 = 1) :
    ∃ a∈allowed, ∃ b∈allowed, G a b ∧ (f a+w a b)%2 ≠ f b%2 := by
  by_cases bad : ∃ a∈allowed, ∃ b∈allowed, G a b ∧ (f a+w a b)%2 ≠ f b%2
  · exact bad
  · have preserve (a b : α) (ha : a∈allowed) (hb : b∈allowed) (e : G a b) :
        (f a+w a b)%2 = f b%2 := by
      exact Classical.byContradiction (fun h => bad ⟨a,ha,b,hb,e,h⟩)
    have uniform (xs : List α) (sub : xs ⊆ allowed) (h : Valid G xs z) :
        Valid (fun a b => (f a + w a b)%2 = f b%2) xs z := by
      induction xs with
      | nil => trivial
      | cons a xs ih =>
        have sub' : xs ⊆ allowed := fun {_} h => sub (List.mem_cons_of_mem _ h)
        exact ⟨preserve a _ (sub (by simp)) (head_mem sub' hz) h.1, ih sub' h.2⟩
    have p := parity_along f w xs z (uniform xs sub path)
    rw [closed] at p
    omega

/-- A parity obstruction on the augmented shell gives an odd simple cycle with
at most one nonordinary directed edge. -/
theorem extract_of_violation (E G : α → α → Prop) (w : α → α → Nat) (allowed : List α) (o : α)
    (routes : ∀ v∈allowed, Nonempty (RoundRoutes E w allowed o v))
    (violation : ∀ f : α → Nat, ∃ a∈allowed, ∃ b∈allowed, G a b ∧
      (f a+w a b)%2 ≠ f b%2) :
    ∃ a∈allowed, ∃ b∈allowed, G a b ∧ ∃ ys c,
      OddCycle (fun v u => E v u ∨ (v=a ∧ u=b)) w ys c ∧ ys⊆allowed ∧
      ys.length ≤ allowed.length := by
  classical
  let route (v : α) (hv : v∈allowed) := Classical.choice (routes v hv)
  let f (v : α) : Nat := if h : v∈allowed then (route v h).go.cost w else 0
  obtain ⟨a,ha,b,hb,edge,violated⟩ := violation f
  refine ⟨a,ha,b,hb,edge,?_⟩
  let allowedEdge (v u : α) := E v u ∨ (v=a ∧ u=b)
  let go := (route a ha).go.mono (F := allowedEdge) (fun _ _ e => Or.inl e)
  let back := (route b hb).back.mono (F := allowedEdge) (fun _ _ e => Or.inl e)
  let step : Route allowedEdge allowed a b := .edge ha (Or.inr ⟨rfl,rfl⟩)
  let walk := (go.join step).join back
  have wgo : go.cost w = f a := by simp [go, f, ha, Route.mono, Route.cost]
  have wback : back.cost w = f b := by
    change (route b hb).back.cost w = f b
    simp [f,hb,(route b hb).same]
  have wstep : step.cost w = w a b := by simp [step, Route.edge, Route.cost, weight]
  have wodd : weight w walk.sources o % 2=1 := by
    change ((go.join step).join back).cost w % 2=1
    rw [Route.cost_join, Route.cost_join, wgo, wstep, wback]
    omega
  obtain ⟨ys,c,cycle,hsub,hlen⟩ := extract_odd_cycle_length allowedEdge w
    walk.sources allowed o walk.included walk.head walk.valid wodd
  exact ⟨ys,c,cycle,fun {_} h => walk.included (hsub h),hlen⟩


/-- Given a possibly diagonal-augmented odd boundary walk and paths connecting the
    allowed vertices by ordinary edges, extract an odd simple cycle. Every edge of
    the cycle is ordinary except possibly one specified directed edge of the original
    augmented graph. Simplicity precludes a second occurrence of that edge. -/
theorem extract (E G : α → α → Prop) (w : α → α → Nat) (allowed xs : List α) (o z : α)
    (routes : ∀ v∈allowed, Nonempty (RoundRoutes E w allowed o v))
    (hz : z∈allowed) (sub : xs⊆allowed) (path : Valid G xs z)
    (closed : xs.headD z=z) (odd : weight w xs z%2=1) :
    ∃ a∈allowed, ∃ b∈allowed, G a b ∧ ∃ ys c,
      OddCycle (fun v u => E v u ∨ (v=a ∧ u=b)) w ys c ∧ ys⊆allowed ∧
      ys.length ≤ allowed.length :=
  extract_of_violation E G w allowed o routes
    (fun f => bad_edge G f w xs allowed z hz sub path closed odd)

private theorem from_within (w : Cell → Cell → Nat) (symm : ∀ a b, w a b=w b a)
    {ss : List Cell} {o v : Cell} (path : Within (regionOf ss) o v) :
    Nonempty (RoundRoutes Adj w ss o v) := by
  induction path with
  | refl _ => exact ⟨.mk (.empty ..) (.empty ..) rfl⟩
  | @snoc a b p h hb ih =>
    obtain ⟨r⟩ := ih
    let next : Route Adj ss a b := .edge p.finish h
    let prev : Route Adj ss b a := .edge hb (adj_symm h)
    refine ⟨⟨r.go.join next, prev.join r.back,?_⟩⟩
    rw [Route.cost_join, Route.cost_join, r.same]
    simp [next,prev,Route.cost,Route.edge,weight,symm a b,Nat.add_comm]

/-- Specialization to the actual adjacency graph of a connected enclosure shell. -/
theorem shell_cycle {ss : List Cell} (conn : Connected (regionOf ss))
    (G : Cell → Cell → Prop) (w : Cell → Cell → Nat) (symm : ∀ a b, w a b=w b a)
    (xs : List Cell) (z : Cell) (hz : z∈ss) (sub : xs⊆ss)
    (path : Valid G xs z) (closed : xs.headD z=z) (odd : weight w xs z%2=1) :
    ∃ a∈ss, ∃ b∈ss, G a b ∧ ∃ ys c,
      OddCycle (fun v u => Adj v u ∨ (v=a ∧ u=b)) w ys c ∧ ys⊆ss ∧
      ys.length ≤ ss.length :=
  extract Adj G w ss xs z z
    (fun v hv => from_within w symm (conn z hz v hv)) hz sub path closed odd

theorem shell_cycle_of_violation {ss : List Cell} (conn : Connected (regionOf ss))
    (G : Cell → Cell → Prop) (w : Cell → Cell → Nat) (symm : ∀ a b, w a b=w b a)
    (violation : ∀ f : Cell → Nat, ∃ a∈ss, ∃ b∈ss, G a b ∧
      (f a+w a b)%2 ≠ f b%2) :
    ∃ a∈ss, ∃ b∈ss, G a b ∧ ∃ ys c,
      OddCycle (fun v u => Adj v u ∨ (v=a ∧ u=b)) w ys c ∧ ys⊆ss ∧
      ys.length ≤ ss.length := by
  obtain ⟨o,ho,_⟩ := violation (fun _ => 0)
  exact extract_of_violation Adj G w ss o
    (fun v hv => from_within w symm (conn o ho v hv)) violation

end Trihex.FundamentalCycle
