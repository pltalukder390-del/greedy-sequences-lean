module

public import Conjectures.Windows.Core

/-!
# A contraction proof for observables on exact digit windows

At one fixed length every state can reach the same vertex. One subblock
therefore contributes exactly the same number for every starting state.
This gives a geometric contraction without any Markov chain imports.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Strip
open Finset

def tally (f : ℤ → ℤ) (x : ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, f (x+i)

theorem tally_add (f : ℤ → ℤ) (x : ℤ) (n m : ℕ) :
    tally f x (n+m) = tally f x n + tally f (x+n) m := by
  simp only [tally,sum_range_add,Nat.cast_add,add_assoc]

theorem tally_bounds {f : ℤ → ℤ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (x : ℤ) (n : ℕ) : 0 ≤ tally f x n ∧ tally f x n ≤ n := by
  refine ⟨sum_nonneg (fun i _ => (hf (x+i)).1),?_⟩
  exact (sum_le_sum (s := range n) (fun i _ => (hf (x+i)).2)).trans (by simp)

theorem partition_tally (f : ℤ → ℤ) (q : ℤ) (B n : ℕ) :
    tally f (B*q) (B*n) = ∑ i ∈ range n, tally f (B*(q+i)) B := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Nat.mul_succ,tally_add,ih,sum_range_succ,Nat.cast_mul,mul_add]

def block (b : ℕ) (f : ℤ → ℤ) (k : ℕ) (x : ℤ) : ℤ :=
  tally f ((b:ℤ)^k*x) (b^k)

theorem expand (b : ℕ) (f : ℤ → ℤ) (k l : ℕ) (x : ℤ) :
    block b f (k+l) x = ∑ r ∈ range (b^k), block b f l (loc b k r x) := by
  have eq := partition_tally f ((b:ℤ)^k*x) (b^l) (b^k)
  rw [Nat.cast_pow,Nat.mul_comm,← pow_add,← mul_assoc,mul_comm ((b:ℤ)^l),← pow_add] at eq
  exact eq

variable {b H k : ℕ} {S : Strip b} {f : ℤ → ℤ} {x y : ℤ}

/-- Observables depending only on the window and taking values 0 or 1. -/
structure Observable (S : Strip b) (H : ℕ) (f : ℤ → ℤ) : Prop where
  bits : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  equal : ∀ x y, S.dom x → S.dom y → S.Same H x y → f x = f y

theorem Observable.blocks (o : S.Observable H f) (e : S.Exact H)
    (hx : S.dom x) (hy : S.dom y) (h : S.Same H x y) (l : ℕ) :
    block b f l x = block b f l y := by
  unfold block tally
  apply sum_congr rfl
  intro r hr
  have hs := mem_range.mp hr
  exact o.equal _ _ (inside hx hs) (inside hy hs) (e.suffix hx hy h hs)

private theorem other_terms (g : ℕ → ℤ) {r u : ℕ} (hr : r < u)
    {a w : ℤ} (bd : ∀ i < u, a ≤ g i ∧ g i ≤ a+w) :
    ((u:ℤ)-1)*a + g r ≤ ∑ i ∈ range u, g i ∧
    ∑ i ∈ range u, g i ≤ ((u:ℤ)-1)*(a+w)+g r := by
  have hit := mem_range.mpr hr
  rw [← sum_erase_add _ g hit]
  have count : (↑((range u).erase r).card:ℤ) = (u:ℤ)-1 := by
    rw [card_erase_of_mem hit,card_range]; omega
  have le : ∀ i ∈ (range u).erase r, a ≤ g i ∧ g i ≤ a+w :=
    fun i h => bd i (mem_range.mp (mem_of_mem_erase h))
  have left := sum_le_sum (s := (range u).erase r) fun i hi => (le i hi).1
  have right := sum_le_sum (s := (range u).erase r) fun i hi => (le i hi).2
  simp only [sum_const,nsmul_eq_mul,count] at left right
  exact ⟨add_le_add_left left _,add_le_add_left right _⟩

/-- The width for a block of length (b^k)^j is at most (b^k-1)^j.
The lower endpoint is common to *all* centers, including both rays. -/
theorem contraction (o : S.Observable H f) (e : S.Exact H)
    (hy : S.dom y) (reach : ∀ x, S.dom x → S.Path H x k y) (j : ℕ) :
    ∃ a : ℤ, 0 ≤ a ∧ a+((b:ℤ)^k-1)^j ≤ (b:ℤ)^(k*j) ∧
      ∀ x, S.dom x → a ≤ block b f (k*j) x ∧
        block b f (k*j) x ≤ a+((b:ℤ)^k-1)^j := by
  induction j with
  | zero =>
    refine ⟨0,le_rfl,by simp,fun x _ => ?_⟩
    simpa [block,tally] using o.bits x
  | succ j ih =>
    obtain ⟨a,ha,bound,all⟩ := ih
    let z := block b f (k*j) y
    let u := (b:ℤ)^k-1
    have hu : 0 ≤ u := by
      have hb : 0 < b := by have := S.hb; omega
      have : 0 < (b:ℤ)^k := by positivity
      unfold u; omega
    have ⟨hz,hz'⟩ := all y hy
    rw [show k*(j+1) = k+k*j by ring,pow_succ']
    refine ⟨u*a+z,add_nonneg (mul_nonneg hu ha) (ha.trans hz),?_,?_⟩
    · rw [pow_add]
      have big := mul_le_mul_of_nonneg_left bound hu
      unfold u z at *
      linarith
    intro x hx
    obtain ⟨_,_,r,hr,same⟩ := reach x hx
    have both := other_terms (fun i => block b f (k*j) (loc b k i x)) hr
      (fun i hi => all _ (inside hx hi))
    rw [o.blocks e (inside hx hr) hy same,Nat.cast_pow] at both
    rw [expand]
    exact ⟨both.1,by unfold u; rw [add_right_comm,← mul_add]; exact both.2⟩

end Greedy.Strip
