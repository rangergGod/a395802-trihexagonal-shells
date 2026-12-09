import Trihex.Model

/-! # Connectivity for all proper axial hexagons

The six sides are x=0,a, y=0,b and x+y=d,a+b−e. The two cut depths d,e are
strictly between zero and each rectangular side length. All statements are
on the infinite incidence graph, including the unbounded exterior. -/

namespace Trihex.StripTopology

structure Hexagon where
  a : Int
  b : Int
  d : Int
  e : Int
  proper : 0 < d ∧ d < a ∧ d < b ∧ 0 < e ∧ e < a ∧ e < b

namespace Hexagon

variable (B : Hexagon)

def closed (x y : Int) : Prop :=
  0 ≤ x ∧ x ≤ B.a ∧ 0 ≤ y ∧ y ≤ B.b ∧ B.d ≤ x+y ∧ x+y ≤ B.a+B.b-B.e
def strict (x y : Int) : Prop :=
  0 < x ∧ x < B.a ∧ 0 < y ∧ y < B.b ∧ B.d < x+y ∧ x+y < B.a+B.b-B.e

/-- All faces entirely inside the polygon, and its strictly interior sites. -/
def filled : Region
  | .site (x,y) => B.strict x y
  | .up (x,y) => B.closed x y ∧ B.closed (x+1) y ∧ B.closed x (y+1)
  | .down (x,y) => B.closed (x+1) (y+1) ∧ B.closed (x+1) y ∧ B.closed x (y+1)

/-- A triangular face belongs to the fixed inner core when at least two of its
corners are strict interior sites. -/
def two (a b c : Prop) : Prop := (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)

def insideCore : Region
  | .site (x,y) => B.strict x y
  | .up (x,y) => two (B.strict x y) (B.strict (x+1) y) (B.strict x (y+1))
  | .down (x,y) => two (B.strict (x+1) (y+1)) (B.strict (x+1) y) (B.strict x (y+1))

theorem insideCore_filled (c : Cell) (h : B.insideCore c) : B.filled c := by
  cases c with
  | site xy => exact h
  | up xy | down xy =>
    obtain ⟨x,y⟩ := xy
    simp only [insideCore,two,filled,strict,closed] at *
    omega

private theorem coreRefl {x y : Int} (h : B.strict x y) : Within B.insideCore (.site (x,y)) (.site (x,y)) := .refl h

private theorem edgeX {x y : Int} (s : B.strict x y) (t : B.strict (x+1) y) :
    Within B.insideCore (.site (x,y)) (.site (x+1,y)) := by
  have f : B.insideCore (.up (x,y)) := by simp only [insideCore, two, strict] at *; omega
  exact ((B.coreRefl s).snoc (by simp [Adj,upCorner]) f).snoc
    (by simp [Adj,upCorner]) t

private theorem edgeY {x y : Int} (s : B.strict x y) (t : B.strict x (y+1)) :
    Within B.insideCore (.site (x,y)) (.site (x,y+1)) := by
  have f : B.insideCore (.up (x,y)) := by simp only [insideCore, two, strict] at *; omega
  exact ((B.coreRefl s).snoc (by simp [Adj,upCorner]) f).snoc
    (by simp [Adj,upCorner]) t

private theorem edgeD {x y : Int} (s : B.strict x y) (t : B.strict (x+1) (y-1)) :
    Within B.insideCore (.site (x,y)) (.site (x+1,y-1)) := by
  have f : B.insideCore (.up (x,y-1)) := by simp only [insideCore, two, strict] at *; omega
  exact ((B.coreRefl s).snoc (by simp [Adj,upCorner]) f).snoc
    (by simp [Adj,upCorner]) t

/-- An explicit shortest-path style recursion moves monotonically in all
three axial coordinates until the two lattice sites coincide. -/
theorem between_core_sites (x y u v : Int) (s : B.strict x y) (t : B.strict u v) :
    Within B.insideCore (.site (x,y)) (.site (u,v)) := by
  by_cases h1 : x < u
  · by_cases h2 : v < y
    · have next : B.strict (x+1) (y-1) := by simp only [strict] at *; omega
      exact (B.edgeD s next).trans (between_core_sites (x+1) (y-1) u v next t)
    · have next : B.strict (x+1) y := by simp only [strict] at *; omega
      exact (B.edgeX s next).trans (between_core_sites (x+1) y u v next t)
  · by_cases h2 : u < x
    · by_cases h3 : y < v
      · have next : B.strict (x-1) (y+1) := by simp only [strict] at *; omega
        have back : Within B.insideCore (.site (x-1,y+1)) (.site (x,y)) := by
          simpa using B.edgeD next (by simpa using s)
        exact back.reverse.trans (between_core_sites (x-1) (y+1) u v next t)
      · have next : B.strict (x-1) y := by simp only [strict] at *; omega
        have back : Within B.insideCore (.site (x-1,y)) (.site (x,y)) := by
          simpa using B.edgeX next (by simpa using s)
        exact back.reverse.trans (between_core_sites (x-1) y u v next t)
    · have hxu : u=x := by omega
      subst u
      by_cases h3 : y < v
      · have next : B.strict x (y+1) := by simp only [strict] at *; omega
        exact (B.edgeY s next).trans (between_core_sites x (y+1) x v next t)
      · by_cases h4 : v < y
        · have next : B.strict x (y-1) := by simp only [strict] at *; omega
          have back : Within B.insideCore (.site (x,y-1)) (.site (x,y)) := by
            simpa using B.edgeY next (by simpa using s)
          exact back.reverse.trans (between_core_sites x (y-1) x v next t)
        · have h : v=y := by omega
          subst v
          exact .refl s
termination_by (u-x).toNat+(x-u).toNat+(v-y).toNat+(y-v).toNat
decreasing_by all_goals omega

theorem between_sites (x y u v : Int) (s : B.strict x y) (t : B.strict u v) :
    Within B.filled (.site (x,y)) (.site (u,v)) :=
  (B.between_core_sites x y u v s t).mono B.insideCore_filled

/-- The face support theorem holds after arbitrary deletion of peripheral
faces, provided the fixed inner core survives. -/
theorem leaf_to_inside_site (R : Region) (keep : ∀ c, B.insideCore c → R c)
    (c : Cell) (hc : R c) (filled : B.filled c) :
    ∃ x y, B.strict x y ∧ Within R (.site (x,y)) c := by
  have proper := B.proper
  have base {x y : Int} (h : B.strict x y) : Within R (.site (x,y)) (.site (x,y)) :=
    .refl (keep _ h)
  cases c with
  | site xy => exact ⟨xy.1, xy.2, filled, .refl hc⟩
  | up xy =>
    obtain ⟨x,y⟩ := xy
    have someSite : B.strict x y ∨ B.strict (x+1) y ∨ B.strict x (y+1) := by
      simp only [Hexagon.filled,strict,closed] at *; omega
    rcases someSite with h | h | h
    all_goals exact ⟨_,_,h,(base h).snoc (by simp [Adj,upCorner]) hc⟩
  | down xy =>
    obtain ⟨x,y⟩ := xy
    have someSite : B.strict (x+1) (y+1) ∨ B.strict (x+1) y ∨ B.strict x (y+1) := by
      simp only [Hexagon.filled,strict,closed] at *; omega
    rcases someSite with h | h | h
    all_goals exact ⟨_,_,h,(base h).snoc (by simp [Adj,downCorner]) hc⟩

theorem has_inside_site (c : Cell) (hc : B.filled c) :
    ∃ x y, B.strict x y ∧ Within B.filled (.site (x,y)) c :=
  B.leaf_to_inside_site B.filled B.insideCore_filled c hc hc

/-- Every choice of retained peripheral inner triangles leaves the hole connected. -/
theorem inside_connected (R : Region) (keep : ∀ c, B.insideCore c → R c)
    (inside : ∀ c, R c → B.filled c) : Connected R := by
  intro x hx y hy
  obtain ⟨a,b,ha,pa⟩ := B.leaf_to_inside_site R keep x hx (inside x hx)
  obtain ⟨c,d,hc,pc⟩ := B.leaf_to_inside_site R keep y hy (inside y hy)
  exact (pa.reverse.trans ((B.between_core_sites a b c d ha hc).mono keep)).trans pc

theorem filled_connected : Connected B.filled :=
  B.inside_connected B.filled B.insideCore_filled (fun _ h => h)

theorem insideCore_connected : Connected B.insideCore :=
  B.inside_connected B.insideCore (fun _ h => h) B.insideCore_filled

/-- The permanent exterior includes all external lattice sites and all
faces with at least two external vertices. Additional exterior faces that
touch one external site can be freely adjoined. -/
def far : Region
  | .site (x,y) => ¬ B.closed x y
  | .up (x,y) => two (¬ B.closed x y) (¬ B.closed (x+1) y) (¬ B.closed x (y+1))
  | .down (x,y) => two (¬ B.closed (x+1) (y+1)) (¬ B.closed (x+1) y) (¬ B.closed x (y+1))

private theorem outX {x y : Int} (h : ¬ B.closed x y) (h' : ¬ B.closed (x+1) y) :
    Within B.far (.site (x,y)) (.site (x+1,y)) := by
  have f : B.far (.up (x,y)) := Or.inl ⟨h,h'⟩
  exact ((Within.refl (P := B.far) (a := .site (x,y)) h).snoc (by simp [Adj,upCorner]) f).snoc
    (by simp [Adj,upCorner]) h'

private theorem outY {x y : Int} (h : ¬ B.closed x y) (h' : ¬ B.closed x (y+1)) :
    Within B.far (.site (x,y)) (.site (x,y+1)) := by
  have f : B.far (.up (x,y)) := Or.inr (Or.inl ⟨h,h'⟩)
  exact ((Within.refl (P := B.far) (a := .site (x,y)) h).snoc (by simp [Adj,upCorner]) f).snoc
    (by simp [Adj,upCorner]) h'

private abbrev anchor := Cell.site (-1,-1)

private theorem outsideRow (x : Int) : Within B.far anchor (.site (x,-1)) := by
  apply alongInt (fun t => .site (t,-1))
  · intro i; simp [far,closed]
  · intro i; apply B.outX <;> simp [closed]

private theorem outsideCol (x y : Int) (h : x < 0 ∨ B.a < x) :
    Within B.far anchor (.site (x,y)) := by
  apply (B.outsideRow x).trans
  apply alongInt (fun t => .site (x,t))
  · intro i; simp only [far,closed]; omega
  · intro i; apply B.outY <;> simp only [closed] <;> omega

private theorem segment {R : Region} (f : Int → Cell) (a b : Int) (hab : a ≤ b)
    (hf : ∀ i, a ≤ i → i ≤ b → R (f i))
    (step : ∀ i, a ≤ i → i < b → Within R (f i) (f (i+1))) : Within R (f a) (f b) := by
  have move (k : Nat) (hk : a+(k:Int) ≤ b) : Within R (f a) (f (a+(k:Int))) := by
    induction k with
    | zero => simpa using (Within.refl (hf a (by omega) (by omega)))
    | succ k ih =>
      simpa [Int.natCast_succ,Int.add_assoc] using
        (ih (by omega)).trans (step (a+(k:Int)) (by omega) (by omega))
  have h := move (b-a).toNat (by omega)
  have eqn : a+((b-a).toNat:Int)=b := by omega
  rwa [eqn] at h

theorem to_outside_site (x y : Int) (h : ¬ B.closed x y) : Within B.far anchor (.site (x,y)) := by
  by_cases good : x < 0 ∨ B.a < x
  · exact B.outsideCol x y good
  have al : 0 ≤ x ∧ x ≤ B.a := by omega
  by_cases left : y < 0 ∨ B.b < y ∨ x+y < B.d
  · apply (B.outsideCol (-1) y (by omega)).trans
    apply segment (fun t => .site (t,y)) (-1) x (by omega)
    · intro i hi hi'; simp only [far,closed]; omega
    · intro i hi hi'; apply B.outX <;> simp only [closed] <;> omega
  · have right : B.a+B.b-B.e < x+y := by simp only [closed] at h; omega
    apply (B.outsideCol (B.a+1) y (by omega)).trans
    apply Within.reverse
    apply segment (fun t => .site (t,y)) x (B.a+1) (by omega)
    · intro i hi hi'; simp only [far,closed]; omega
    · intro i hi hi'; apply B.outX <;> simp only [closed] <;> omega

/-- The maximal possible exterior includes each triangular face that
has at least one external lattice vertex. -/
def unbounded : Region
  | .site (x,y) => ¬ B.closed x y
  | .up (x,y) => ¬ B.closed x y ∨ ¬ B.closed (x+1) y ∨ ¬ B.closed x (y+1)
  | .down (x,y) => ¬ B.closed (x+1) (y+1) ∨ ¬ B.closed (x+1) y ∨ ¬ B.closed x (y+1)

theorem far_unbounded (c : Cell) (h : B.far c) : B.unbounded c := by
  cases c with
  | site xy => exact h
  | up xy | down xy =>
    obtain ⟨x,y⟩ := xy
    simp only [far,unbounded,two] at *
    grind

/-- Every choice of retained peripheral outer triangles leaves the exterior connected. -/
theorem outside_connected (R : Region) (keep : ∀ c, B.far c → R c)
    (outside : ∀ c, R c → B.unbounded c) : Connected R := by
  have paths : ∀ c, R c → Within R anchor c := by
    intro c hc
    have he := outside c hc
    cases c with
    | site v => exact (B.to_outside_site v.1 v.2 he).mono keep
    | up xy =>
      obtain ⟨x,y⟩ := xy
      rcases he with h | h | h
      all_goals exact ((B.to_outside_site _ _ h).mono keep).snoc (by simp [Adj,upCorner]) hc
    | down xy =>
      obtain ⟨x,y⟩ := xy
      rcases he with h | h | h
      all_goals exact ((B.to_outside_site _ _ h).mono keep).snoc (by simp [Adj,downCorner]) hc
  intro c hc d hd
  exact (paths c hc).reverse.trans (paths d hd)

theorem far_connected : Connected B.far :=
  B.outside_connected B.far (fun _ h => h) B.far_unbounded

end Hexagon
end Trihex.StripTopology
