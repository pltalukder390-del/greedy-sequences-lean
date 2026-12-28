module

public import Conjectures.Greedy.Automatic

/-!
# Aligned blocks for automatic sequences and finitely generated kernels
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy

variable {b : ℕ} {σ : Type}

theorem equal_words (hb : 2 ≤ b) (M : DFA (Fin b) σ)
    {u v : List (Fin b)} (he : M.eval u = M.eval v)
    (k t : ℕ) (ht : t < b^k) :
    ∃ w z : List (Fin b), M.eval w = M.eval z ∧
      readDigits w = b^k * readDigits u + t ∧
      readDigits z = b^k * readDigits v + t := by
  induction k generalizing t with
  | zero =>
    rw [pow_zero] at ht
    exact ⟨u,v,he,by simp [show t = 0 by omega],by simp [show t = 0 by omega]⟩
  | succ k ih =>
    have hb' : 0 < b := by omega
    rw [pow_succ] at ht
    obtain ⟨w,z,he',hw,hz⟩ := ih (t/b) ((Nat.div_lt_iff_lt_mul hb').mpr ht)
    let d : Fin b := ⟨t%b,Nat.mod_lt t hb'⟩
    have comp (n : ℕ) : b*(b^k*n+t/b)+d.val = b^(k+1)*n+t := by
      change b*(b^k*n+t/b)+t%b = _
      rw [pow_succ,mul_add,add_assoc,Nat.div_add_mod]
      ring
    refine ⟨w ++ [d],z ++ [d],?_,?_,?_⟩
    · rw [DFA.eval_append_singleton,DFA.eval_append_singleton,he']
    · rw [readDigits_append,hw,comp]
    · rw [readDigits_append,hz,comp]

/-- A finite family of states, each determining all its aligned blocks. -/
def FiniteBlocks (b : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (key : ℕ → σ),
    ∀ p q, key p = key q → ∀ k r : ℕ, r < b^k → f (b^k*p+r) = f (b^k*q+r)

theorem AutomaticOutput.blocks {f : ℕ → ℤ} (h : AutomaticOutput b f) :
    FiniteBlocks b f := by
  obtain ⟨hb,σ,fin,M,out,hm⟩ := h
  choose word hw using readDigits_surjective hb
  refine ⟨σ,fin,fun n => M.eval (word n),fun p q he k r hr => ?_⟩
  obtain ⟨w,z,hz,hw',hz'⟩ := equal_words hb M (u := word p) (v := word q) he k r hr
  rw [hw] at hw' hz'
  rw [← hw',← hz',← hm,← hm,hz]

open Finset

/-- Containment of the entire b-kernel in a finitely generated ℤ-module
of sequences. In particular the usual definition of b-regularity implies
this property by taking generators of the span of the kernel. -/
def Regular (b : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ (d : ℕ) (v : Fin d → ℕ → ℤ),
    ∀ k r : ℕ, r < b^k → ∃ c : Fin d → ℤ,
      ∀ n, f (b^k*n+r) = ∑ i, c i * v i n

theorem Regular.binary {f : ℕ → ℤ} (h : Regular b f) :
    FiniteBlocks b (fun n => f n % 2) := by
  obtain ⟨d,v,all⟩ := h
  let key : ℕ → (Fin d → Fin 2) :=
    fun n i => ⟨(v i n % 2).toNat,by omega⟩
  refine ⟨_,inferInstance,key,fun p q he k r hr => ?_⟩
  obtain ⟨c,hc⟩ := all k r hr
  have dvd : (2:ℤ) ∣ f (b^k*p+r)-f (b^k*q+r) := by
    rw [hc,hc,← sum_sub_distrib]
    apply dvd_sum
    intro i _
    have he' : (v i p % 2).toNat = (v i q % 2).toNat :=
      congrArg Fin.val (congrFun he i)
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (by omega) _
  dsimp only
  omega

end Greedy
