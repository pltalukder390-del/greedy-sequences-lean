module

public import FollowUp.WideTheorem
public import FollowUp.WideData.Access
public import FollowUp.WideFrequency
public import FollowUp.Density

/-!
# Natural density 11/26 and uniform frequencies of finite patterns
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

open Local

def Represents (f : ℕ → Bool) (a : ℕ → ℤ) := ∀ n, f n=true ↔ Occurs a n

theorem sum_count {f : ℕ → Bool} {a : ℕ → ℤ} {F G : Form} (v : Represents f a)
    (h : Run F G a) (n : ℕ) : countTerms a n=total f 1 n := by
  have m : total f 1 n=((range n).filter (fun j => f (1+j)=true)).card := by
    rw [total,← Nat.cast_id ((range n).filter (fun j => f (1+j)=true)).card,←sum_boole]
    apply sum_congr rfl
    intro j _
    cases f (1+j) <;> simp
  rw [m,countTerms,Int.toNat_natCast]
  apply congrArg Nat.cast
  apply card_bij (fun i _ => (a i).toNat-1)
  · intro i l
    have p := h.growth i
    simp only [mem_filter,mem_range] at l ⊢
    exact ⟨by omega,(v _).mpr ⟨i,by omega⟩⟩
  · intro i _ j _ e
    have := h.growth i
    have := h.growth j
    exact h.inc.injective (by omega)
  intro j b
  simp only [mem_filter,mem_range] at b
  obtain ⟨i,t⟩ := (v _).mp b.2
  have := h.growth i
  exact ⟨i,by simp only [mem_filter,mem_range]; omega,by omega⟩

theorem density_of_frequencies {f : ℕ → Bool} {a : ℕ → ℤ} {F G : Form}
    (v : Represents f a) (h : Run F G a) (u : SameFrequencies f pattern 26) :
    HasDensity a 11 26 := by
  have s := single u
  rw [numerator] at s
  refine ⟨by decide,fun K _ => ?_⟩
  obtain ⟨N,g⟩ := s K
  refine ⟨N,fun x l => ?_⟩
  have w := g 1 x l
  rw [sum_count v h]
  have eq : |26*(total f 1 x : ℤ)-11*x|=(error f 11 26 1 x:ℤ) := by
    unfold error delta
    rcases le_total (11*(x:ℤ)) (26*(total f 1 x:ℤ)) with q|q
    · rw [abs_of_nonneg (sub_nonneg.mpr q)]; omega
    · rw [abs_of_nonpos (sub_nonpos.mpr q)]; omega
  norm_num only [Nat.cast_ofNat]
  rw [eq]
  exact_mod_cast w

namespace Binary

noncomputable def bits := S.out ∘ Compact.key store

theorem represents : Represents bits (listOf D.stream) :=
  (reduced.residues valid).take

theorem frequencies : SameFrequencies bits pattern 26 :=
  Local.frequencies (pathsChecked.patches reduced valid) (by decide) (by decide) period

end Binary

/-- Every finite Boolean pattern test has a uniform limiting frequency.
Its numerator counts the successes in the 26 cyclic positions. -/
theorem word_frequencies {a : ℕ → ℤ} (h : Run plus backward a) :
    ∃ f, Represents f a ∧ SameFrequencies f pattern 26 := by
  rw [h.unique Binary.valid.run]
  exact ⟨_,Binary.represents,Binary.frequencies⟩

theorem density {a : ℕ → ℤ} (h : Run plus backward a) : HasDensity a 11 26 := by
  obtain ⟨_,v,u⟩ := word_frequencies h
  exact density_of_frequencies v h u

end Greedy.DyadicPair
