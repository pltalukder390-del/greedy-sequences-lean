module

public import FollowUp.WidePhase

/-!
# Periodic subblocks in every sufficiently large dyadic block
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

/-- Every aligned block of H times a dyadic length contains a full
dyadic subblock that agrees with a shift of w. -/
def Patches (f w : ℕ → Bool) (H : ℕ) :=
  ∀ n k, ∃ j<H, ∃ t, ∀ i<2^k, f (2^k*(H*n+j)+i)=w (t+i)

namespace Routes.Valid
open Compact
variable {C : Pages} {S : Compact} {R : Routes} {i j n t : ℕ}

theorem cycle (v : R.Valid S) (i : ℕ) : S.cycles i := by
  obtain ⟨a,b,c⟩ := v.steps (i%26) (by omega)
  unfold Compact.cycles phase pattern at *
  rw [Nat.mod_mod] at a b c
  rw [show (2*(i%26))%26=2*i%26 by omega] at b
  rw [show (2*(i%26)+1)%26=(2*i+1)%26 by omega] at c
  exact ⟨a,b,c⟩

theorem to_child (v : R.Valid S) (t : ℕ) (w : j<2) :
    S.step (phase t) j=phase (2*t+j) := by
  interval_cases j
  · rw [add_zero]; exact (v.cycle t).2.1
  · exact (v.cycle t).2.2

theorem enter (v : R.Valid S) (g : S.Valid C) (h : C.table.Valid)
    (k : ℕ) (l : R.dist (key C n)≤k) :
    ∃ j<2^k, ∃ t, key C (2^k*n+j)=phase t := by
  induction k generalizing n with
  | zero =>
    obtain ⟨_,f,_⟩ := v.paths (key C n) (g.morphism h n).1
    exact ⟨0,by decide,R.index (key C n),by simpa using f (by omega)⟩
  | succ k ih =>
    have d := (v.paths (key C n) (g.morphism h n).1).2.2
    let j := R.digit (key C n)
    have b : j<2 := Nat.mod_lt _ (by decide)
    have z : R.dist (key C (2*n+j))≤k := by
      rw [g.move h n b]
      unfold j
      omega
    obtain ⟨u,r,t,e⟩ := ih z
    refine ⟨2^k*j+u,?_,t,?_⟩
    · rw [pow_succ]
      interval_cases j <;> simp <;> omega
    rw [←e]
    congr 1
    ring

theorem repeat_block (v : R.Valid S) (g : S.Valid C) (h : C.table.Valid)
    (e : key C n=phase t) (k : ℕ) (l : i<2^k) :
    key C (2^k*n+i)=phase (2^k*t+i) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero] at l
    simpa [show i=0 by omega] using e
  | succ k ih =>
    rw [pow_succ'] at l ⊢
    have b : i%2<2 := by omega
    have r := g.move h (2^k*n+i/2) b
    rw [ih (by omega),v.to_child _ b] at r
    simp only [mul_add,add_assoc,Nat.div_add_mod,←mul_assoc] at r
    exact r

theorem patches (v : R.Valid S) (g : S.Valid C) (h : C.table.Valid) :
    Patches (S.out ∘ key C) pattern 65536 := by
  intro n k
  obtain ⟨j,r,t,e⟩ := v.enter g h (n:=n) 16 (v.paths (key C n) (g.morphism h n).1).1
  refine ⟨j,r,2^k*t,fun i l => ?_⟩
  rw [show 65536=2^16 by decide,Function.comp_apply,v.repeat_block g h e k l]
  exact (v.cycle _).1

end Routes.Valid

end Greedy.DyadicPair
