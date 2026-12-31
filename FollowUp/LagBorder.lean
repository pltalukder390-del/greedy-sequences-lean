module

public import FollowUp.LagFrame

/-!
# The five tests at index distance twice the coefficient
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

def onLeft (j : ℕ) (q : Box) : Bool :=
  if j=0 then (q.prev || q.left) && !q.right
  else (q.left || q.right) && !(q.prev && decide (j=1))

def atLow (j : ℕ) (q : Box) : Bool :=
  (!q.left && !q.right && !(q.prev && decide (j=0))) ||
    (q.prev && q.right && decide (j=0))

def atMid (t j : ℕ) (q : Box) : Bool :=
  (q.left || q.right) && !(q.prev && decide (j=0)) && !(q.next && decide (j+1=t))

def atHigh (t j : ℕ) (q : Box) : Bool :=
  (!q.left && !q.right && !(q.next && decide (j+1=t))) ||
    (q.left && q.next && decide (j+1=t))

def onRight (t j : ℕ) (q : Box) : Bool :=
  if j+1=t then (q.right || q.next) && !q.left
  else (q.left || q.right) && !(q.next && decide (j+2=t))

def borderStep (t j : ℕ) (q : Box) : Frame :=
  edge (q.left && decide (j=0)) (onLeft j q) (atLow j q) (atMid t j q)
    (atHigh t j q) (onRight t j q)

variable {t d j : ℕ} {a : ℕ → ℤ} {y : ℤ} {q : Box}

theorem Band.at_low (b : Band t a y q) (p : Law t t d a) (dk : d=2*t) (r : j<t) :
    Hole a (t*(2*(y+j))) ↔ atLow j q=true := by
  have := b.wide
  have big := b.large
  rw [p.even0 dk.le (k := t) (by omega) (by omega),Clean,Double,b.some (by omega) (by omega),
    b.read _ (by omega) (by omega),b.read _ (by omega) (by omega)]
  simp only [atLow,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  grind

theorem Band.at_high (b : Band t a y q) (p : Law t t d a) (dk : d=2*t) (r : j<t) :
    Hole a (t*(2*(y+j+1))) ↔ atHigh t j q=true := by
  have := b.wide
  have big := b.large
  rw [p.even0 dk.le (k := t) (by omega) (by omega),Clean,Double,b.some (by omega) (by omega),
    b.read _ (by omega) (by omega),b.read _ (by omega) (by omega)]
  simp only [atHigh,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  grind

theorem Band.at_mid (b : Band t a y q) (p : Law t t d a) (dk : d=2*t) (r : j<t) :
    Hole a (t*(2*(y+j)+1)) ↔ atMid t j q=true := by
  have := b.wide
  have big := b.large
  rw [p.even1 dk.le (k := t) (by omega) (by omega),Single,b.some (by omega) (by omega),
    b.read _ (by omega) (by omega),b.read _ (by omega) (by omega)]
  simp only [atMid,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  grind

theorem Band.at_prev (b : Band t a y q) (p : Law t t d a) (dk : d=2*t) (r : j<t) :
    Hole a (t*(2*(y+j)-1)) ↔ onLeft j q=true := by
  have := b.wide
  have big := b.large
  rw [show 2*(y+j)-1=2*(y+j-1)+1 by omega,p.even1 dk.le (k := t) (by omega) (by omega),
    Single,b.some (by omega) (by omega),b.read _ (by omega) (by omega),
    b.read _ (by omega) (by omega)]
  unfold onLeft
  split <;> simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] <;>
    grind

theorem Band.at_next (b : Band t a y q) (p : Law t t d a) (dk : d=2*t) (r : j<t) :
    Hole a (t*(2*(y+j)+3)) ↔ onRight t j q=true := by
  have := b.wide
  have big := b.large
  rw [show 2*(y+j)+3=2*(y+j+1)+1 by omega,p.even1 dk.le (k := t) (by omega) (by omega),
    Single,b.some (by omega) (by omega),b.read _ (by omega) (by omega),
    b.read _ (by omega) (by omega)]
  unfold onRight
  split <;> simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] <;>
    grind

end Greedy.Lag
