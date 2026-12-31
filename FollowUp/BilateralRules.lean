module

public import FollowUp.IntegerExtension

/-!
# Translation of the two output lists to integer indices
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral
open Several Centers Thirds

def leftSum (d : ℕ) (b : ℤ → ℤ) (i : ℤ) := b i+b (i+d)
def rightSum (e j : ℕ) (b : ℤ → ℤ) (i : ℤ) := b i+b (i+j)+b (i+e)
def Appears (b : ℤ → ℤ) (x : ℤ) := ∃ i, b i=x

structure Pattern (d e j : ℕ) (b : ℤ → ℤ) : Prop where
  inc : StrictMono b
  left : b (-1) < 0
  right : 0 < b 0
  gap : ∀ i, b (i+1)-b i ≤ 4
  avoidF : ∀ k i, leftSum d b k ≠ b i
  avoidG : ∀ k i, rightSum e j b k ≠ b i
  cover : ∀ x, ¬ Appears b x →
    (∃ k, leftSum d b k=x) ∨ (∃ k, rightSum e j b k=x)

structure Pair (d e j : ℕ) (a : ℕ → ℤ) : Prop where
  hd : 0 < d
  he : 0 < e
  hj : j ≤ e
  run : Run (marks d []) (marks e [j]) a

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {d e j : ℕ}

namespace Pair
variable (h : Pair d e j a)
include h

theorem f : Rule (marks d []) := marked_rule h.hd (by simp)
theorem g : Rule (marks e [j]) := marked_rule h.he (by simp [h.hj])

theorem fs : (marks d []).slope=2 := by
  rw [marked_slope h.hd (by simp)]
  rfl

theorem gs : (marks e [j]).slope=3 := by
  rw [marked_slope h.he (by simp [h.hj])]
  rfl

theorem evalF (i : ℕ) : (marks d []).value a i = a i+a (i+d) :=
  end_eval h.f (marked_head ..) h.fs a i

theorem evalG (i : ℕ) : (marks e [j]).value a i = a i+a (i+j)+a (i+e) :=
  eval_second h.g ⟨rfl,fun _ _ => rfl,rfl⟩ h.hj a i

theorem extension (ev : Trap.Eventual (fun n => Occurs a n)) :
    ∃ b, Nonempty (Extension a b) := extend h.run h.f (marked_head ..) h.fs ev

end Pair

namespace Extension

variable (p : Extension a b)
include p

theorem moveF (d : ℕ) (x : ℤ) (n : ℕ) :
    leftSum d b (x+p.h*(n:ℤ)) = leftSum d b x + 2*p.c*n := by
  unfold leftSum
  rw [add_right_comm x,p.move,p.move]
  ring

theorem moveG (e j : ℕ) (x : ℤ) (n : ℕ) :
    rightSum e j b (x+p.h*(n:ℤ)) = rightSum e j b x + 3*p.c*n := by
  unfold rightSum
  rw [add_right_comm x _ (j:ℤ),add_right_comm x _ (e:ℤ),p.move,p.move,p.move]
  ring

theorem matchF (h : Pair d e j a) (k : ℤ) (hk : 0 ≤ k) :
    (marks d []).value a (p.u+k.toNat) = leftSum d b k+2*p.c := by
  rw [h.evalF,leftSum,p.term _ hk,p.term (k+d) (by omega),
    show (k+d:ℤ).toNat=k.toNat+d by omega,← Nat.add_assoc]
  ring

theorem matchG (h : Pair d e j a) (k : ℤ) (hk : 0 ≤ k) :
    (marks e [j]).value a (p.u+k.toNat) = rightSum e j b k+3*p.c := by
  rw [h.evalG,rightSum,p.term _ hk,p.term (k+j) (by omega),p.term (k+e) (by omega),
    show (k+j:ℤ).toNat=k.toNat+j by omega,show (k+e:ℤ).toNat=k.toNat+e by omega,
    ← Nat.add_assoc,← Nat.add_assoc]
  ring

theorem avoidF (h : Pair d e j a) (k i : ℤ) : leftSum d b k ≠ b i := by
  intro eq
  obtain ⟨n,l⟩ := p.large (min k i)
  have t : 0 ≤ p.h*(n:ℤ) := by positivity
  have r := p.matchF h (k+p.h*(n:ℤ)) (by omega)
  have li : 0 ≤ i+p.h*(n:ℤ) := by omega
  have v := p.term (i+p.h*↑(2*n+1:ℕ)) (by push_cast; nlinarith)
  rw [p.moveF,eq] at r
  rw [p.move] at v
  push_cast at v
  apply h.run.avoids h.hd (p.u+(k+p.h*(n:ℤ)).toNat)
    (p.u+(i+p.h*↑(2*n+1:ℕ)).toNat)
  push_cast
  linarith only [r,v]

theorem avoidG (h : Pair d e j a) (k i : ℤ) : rightSum e j b k ≠ b i := by
  intro eq
  obtain ⟨n,l⟩ := p.large (min k i)
  have t : 0 ≤ p.h*(n:ℤ) := by positivity
  have r := p.matchG h (k+p.h*(n:ℤ)) (by omega)
  have li : 0 ≤ i+p.h*(n:ℤ) := by omega
  have v := p.term (i+p.h*↑(3*n+2:ℕ)) (by push_cast; nlinarith)
  rw [p.moveG,eq] at r
  rw [p.move] at v
  push_cast at v
  apply h.run.swap.avoids h.he (p.u+(k+p.h*(n:ℤ)).toNat)
    (p.u+(i+p.h*↑(3*n+2:ℕ)).toNat)
  push_cast
  linarith only [r,v]

end Extension
end Greedy.Bilateral
