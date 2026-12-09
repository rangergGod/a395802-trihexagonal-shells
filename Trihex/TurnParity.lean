import Trihex.Crossing
import Trihex.Compression

/-! # Crossing parity for a local site-face-site shortcut -/

namespace Trihex.TurnParity

open Crossing

def point (c : Cell) : Site := scaled (center c)
def cost (h a b : Cell) : Nat := weight (query h) (point a) (point b)

private def shift (o v : Site) : Site := (v.1-o.1,v.2-o.2)

private def shiftCell (o : Site) : Cell → Cell
  | .site a => .site (shift o a)
  | .up a => .up (shift o a)
  | .down a => .down (shift o a)

private theorem shift_inj (o : Site) (a b : Cell) (h : shiftCell o a=shiftCell o b) : a=b := by
  cases a <;> cases b <;> simp [shiftCell,shift,Prod.ext_iff] at * <;> omega

private theorem right_shift (o q a b : Site) :
    right (shift o q) (shift o a) (shift o b) ↔ right q a b := by
  have diff (a b t : Int) : (a-t)-(b-t)=a-b := by omega
  simp only [right,shift,diff]
  omega

private theorem shift_weight (o q a b : Site) :
    weight (shift o q) (shift o a) (shift o b) = weight q a b := by
  simp only [weight,right_shift]

private theorem point_shift (o : Site) (c : Cell) : point (shiftCell o c)=shift (sitePoint o) (point c) := by
  obtain ⟨ox,oy⟩ := o
  cases c <;> rename_i v <;> obtain ⟨x,y⟩ := v <;>
    apply Prod.ext <;> simp only [shiftCell,point,shift,scaled,center,sitePoint] <;> omega

private theorem query_shift (o : Site) (c : Cell) : query (shiftCell o c)=shift (sitePoint o) (query c) := by
  obtain ⟨ox,oy⟩ := o
  cases c <;> rename_i v <;> obtain ⟨x,y⟩ := v <;>
    apply Prod.ext <;> simp only [shiftCell,query,shift,scaled,center,sitePoint] <;> omega

private theorem cost_shift (o : Site) (h a b : Cell) :
    cost (shiftCell o h) (shiftCell o a) (shiftCell o b) = cost h a b := by
  simp only [cost,query_shift,point_shift,shift_weight]

set_option maxHeartbeats 2000000

private theorem fixed (h : Cell) (f : Cell) (a b : Site)
    (base : f = .up (0,0) ∨ f = .down (0,0))
    (ha : h ≠ .site a) (hf : h ≠ f) (hb : h ≠ .site b)
    (ea : Adj (.site a) f) (eb : Adj f (.site b)) :
    (cost h (.site a) f+cost h f (.site b))%2=cost h (.site a) (.site b)%2 := by
  rcases base with rfl | rfl
  all_goals simp only [Adj,upCorner,downCorner] at ea eb
  all_goals rcases ea with rfl|rfl|rfl <;> rcases eb with rfl|rfl|rfl
  all_goals cases h <;> rename_i q <;> obtain ⟨x,y⟩ := q
  all_goals simp [cost,point,query,scaled,center,weight,right] at *
  all_goals repeat' split
  all_goals omega

private theorem adj_shift (o : Site) {x y : Cell} (hh : Adj x y) : Adj (shiftCell o x) (shiftCell o y) := by
  cases x <;> cases y <;> simp [Adj,shiftCell,shift,upCorner,downCorner,Prod.ext_iff] at * <;> omega

private theorem turn_at (o : Site) (h f : Cell) (a b : Site)
    (base : shiftCell o f = .up (0,0) ∨ shiftCell o f = .down (0,0))
    (ha : h ≠ .site a) (hf : h ≠ f) (hb : h ≠ .site b)
    (ea : Adj (.site a) f) (eb : Adj f (.site b)) :
    (cost h (.site a) f+cost h f (.site b))%2=cost h (.site a) (.site b)%2 := by
  have ne {s t : Cell} (hh : s ≠ t) : shiftCell o s ≠ shiftCell o t := fun he => hh (shift_inj o s t he)
  have key := fixed (shiftCell o h) (shiftCell o f) (shift o a) (shift o b) base (ne ha) (ne hf)
    (ne hb) (adj_shift o ea) (adj_shift o eb)
  change (cost (shiftCell o h) (shiftCell o (.site a)) (shiftCell o f) +
    cost (shiftCell o h) (shiftCell o f) (shiftCell o (.site b)))%2 =
    cost (shiftCell o h) (shiftCell o (.site a)) (shiftCell o (.site b))%2 at key
  simpa only [cost_shift] using key

/-- A query based at any other cell has unchanged crossing parity when two
    incidence edges around a face are straightened to the lattice edge.
    The result also includes a two-edge backtrack. -/
theorem turn (h f : Cell) (a b : Site)
    (ha : h ≠ .site a) (hf : h ≠ f) (hb : h ≠ .site b)
    (ea : Adj (.site a) f) (eb : Adj f (.site b)) :
    (cost h (.site a) f+cost h f (.site b))%2=cost h (.site a) (.site b)%2 := by
  cases f with
  | site _ => contradiction
  | up o => exact turn_at o h (.up o) a b (Or.inl (by simp [shiftCell,shift])) ha hf hb ea eb
  | down o => exact turn_at o h (.down o) a b (Or.inr (by simp [shiftCell,shift])) ha hf hb ea eb
theorem stay (h : Cell) (v : Site) : cost h (.site v) (.site v)%2=0 := by
  simp [cost,weight,right]

end Trihex.TurnParity
