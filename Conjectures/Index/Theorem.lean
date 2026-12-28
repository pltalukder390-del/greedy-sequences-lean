module

public import Conjectures.Index.Conflict

/-!
# A negative answer to Appendix A.2, question 9

The increasing enumeration for (1,-2,2,1) is not 2-regular. This holds
even if an arbitrary finite prefix is prepended. Its parity and its gap
sequence are not 2-automatic, although membership in the value set is.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

variable {a f : ℕ → ℤ} {c : ℕ}

theorem no_parity_blocks (h : form.Run a) (hf : ∀ n, f (n+c) = a n) :
    ¬ FiniteBlocks 2 (fun n => f n % 2) := by
  rintro ⟨σ,fin,key,blocks⟩
  obtain ⟨p,q,k,r,eq,hr,A,B⟩ := conflict h key c
  have pair (i : ℕ) (hi : i ≤ 3) :
      a (2^k*p+r+i)%2 = a (2^k*q+r+i)%2 := by
    rw [← hf,← hf,add_assoc _ i c,add_assoc _ i c,
      add_assoc _ r (i+c),add_assoc _ r (i+c)]
    exact blocks p q eq k _ (by omega)
  have zero := pair 0 (by decide)
  have three := pair 3 le_rfl
  simp only [add_zero] at zero
  omega

theorem parity_nonautomatic (h : form.Run a) (hf : ∀ n, f (n+c) = a n) :
    ¬ AutomaticOutput 2 (fun n => f n % 2) :=
  fun ha => no_parity_blocks h hf ha.blocks

theorem nonregular (h : form.Run a) (hf : ∀ n, f (n+c) = a n) : ¬ Regular 2 f :=
  fun hr => no_parity_blocks h hf hr.binary

theorem gaps_nonautomatic (h : form.Run a) (hf : ∀ n, f (n+c) = a (n+1) - a n) :
    ¬ AutomaticOutput 2 f := by
  intro ha
  obtain ⟨σ,fin,key,blocks⟩ := ha.blocks
  obtain ⟨p,q,k,r,eq,hr,A,B⟩ := conflict h key c
  have pair (i : ℕ) (hi : i ≤ 2) :
      a (2^k*p+r+(i+1)) - a (2^k*p+r+i) = a (2^k*q+r+(i+1)) - a (2^k*q+r+i) := by
    rw [← add_assoc _ i 1,← add_assoc _ i 1,← hf,← hf,
      add_assoc _ i c,add_assoc _ i c,add_assoc _ r (i+c),add_assoc _ r (i+c)]
    exact blocks p q eq k _ (by omega)
  have zero := pair 0 (by decide)
  have one := pair 1 (by decide)
  have two := pair 2 le_rfl
  norm_num at zero one two
  omega

theorem question_A_2_9 :
    (∃! a, form.Run a) ∧
    ∀ a, form.Run a →
    (∀ ds, ds ∈ machine.accepts ↔ Occurs a (readDigits ds)) ∧
    (∀ i, a (i+1) - a i ≤ 3) ∧
    (∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, (K:ℤ) * |4*countTerms a (n:ℤ) - 3*n| ≤ n) ∧
    (∀ c : ℕ, ∀ f : ℕ → ℤ, (∀ n, f (n+c) = a n) →
      ¬ Regular 2 f ∧ ¬ AutomaticOutput 2 (fun i => f i % 2)) ∧
    ¬ AutomaticOutput 2 (fun n => a (n+1)-a n) :=
  ⟨⟨_,infinite,fun _ h => h.unique infinite⟩,fun _ h =>
    ⟨recognizes h,gap h,density h,fun _ _ hf => ⟨nonregular h hf,parity_nonautomatic h hf⟩,
      gaps_nonautomatic h (c := 0) (fun _ => rfl)⟩⟩

end Greedy.Index
