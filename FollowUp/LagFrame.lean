module

public import FollowUp.LagGrid

/-!
# The state attached to a positive prefix and its two halves
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

structure Frame where
  start : Bool
  miss : Bool
  prev : Bool
  low : Bool
  mid : Bool
  high : Bool
  next : Bool
  deriving DecidableEq, Repr

def initial : Frame := ⟨true,true,false,false,false,false,false⟩

def core (m l r s : Bool) : Frame := ⟨false,m,false,l,r,s,false⟩

def edge (m p l r s q : Bool) : Frame := ⟨false,m,p,l,r,s,q⟩

def Frame.half (f : Frame) (side : Bool) : Box :=
  if side then ⟨f.low,f.mid,f.high,f.next⟩ else ⟨f.prev,f.low,f.mid,f.high⟩

def center (t : ℕ) (n : ℤ) := (t:ℤ)*(2*n)

noncomputable def view (a : ℕ → ℤ) (t : ℕ) (wide : Bool) (n : ℤ) : Frame :=
  ⟨false,bit a n,wide && bit a (t*(2*n-1)),bit a (t*(2*n)),
   bit a (t*(2*n+1)),bit a (t*(2*(n+1))),wide && bit a (t*(2*n+3))⟩

noncomputable def key (a : ℕ → ℤ) (t : ℕ) (wide : Bool) (n : ℕ) : Frame :=
  if n=0 then initial else view a t wide n

noncomputable def box (a : ℕ → ℤ) (t : ℕ) (y : ℤ) : Box :=
  ⟨bit a (y-t),bit a y,bit a (y+t),bit a (y+2*t)⟩

variable {a : ℕ → ℤ} {t d : ℕ} {n : ℕ} {y : ℤ}

theorem Law.output (p : Law t t d a) (wide : Bool) (n : ℕ) :
    (key a t wide n).miss=false ↔ Occurs a n := by
  have z : Hole a 0 := by rintro ⟨i,h⟩; have := p.pos i; omega
  by_cases e : n=0
  · simp [key,e,Lag.initial,show ¬ Occurs a 0 from z]
  simp only [key,ite_eq_right e,view]
  rw [← Bool.not_eq_true,bit_eq,Hole,not_not]

def shift (t : ℕ) (side : Bool) : ℕ := if side then t else 0

theorem shift_le (t : ℕ) (side : Bool) : shift t side ≤ t := by
  cases side <;> simp [shift]

theorem half_wide (a : ℕ → ℤ) (t : ℕ) (n : ℤ) (side : Bool) :
    (view a t true n).half side = box a t (center t n + shift t side) := by
  cases side <;> simp [Frame.half,view,box,center,shift] <;> ring_nf <;> simp

theorem half_core (a : ℕ → ℤ) (t : ℕ) (n : ℤ) (side : Bool) :
    let S := (view a t false n).half side
    let b := box a t (center t n + shift t side)
    S.left=b.left ∧ S.right=b.right := by
  cases side <;> simp [Frame.half,view,box,center,shift] <;> ring_nf
  simp

theorem Law.half_band (p : Law t t d a) (pt : 2 ≤ t) (pn : 0 < n) (side : Bool) :
    Band t a (center t n + shift t side) (box a t (center t n + shift t side)) := by
  have h := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ 2*n by omega) (Int.natCast_nonneg t)
  apply p.band pt
  · unfold center
    omega
  · cases side
    · exact ⟨2*n,by simp [center,shift]⟩
    · exact ⟨2*n+1,by simp [center,shift]; ring⟩

theorem child_cast (t n j : ℕ) (side : Bool) :
    ((2*t*n+(shift t side+j):ℕ):ℤ)=center t n + shift t side + j := by
  unfold center
  push_cast
  ring

end Greedy.Lag
