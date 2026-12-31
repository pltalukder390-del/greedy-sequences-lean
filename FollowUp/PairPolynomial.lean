module

public import FollowUp.PairWeights
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A homogeneous recurrence for the exception enumerator

The variables count omissions and remaining choices. The identity works
over every commutative semiring, including natural numbers and polynomials.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

noncomputable def models (k : ℕ) : Finset (Finset ℤ) := by
  classical
  exact (Ioc (0:ℤ) (stop k)).powerset.filter (Good k)

variable {k : ℕ} {S R : Finset ℤ} {A : Type*} [CommSemiring A]

theorem mem_models : S ∈ models k ↔ Good k S := by
  classical
  rw [models,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.within,h⟩⟩

theorem models_base (pk : k < 2) : models k = {terms seq (stop k)} := by
  ext S
  rw [mem_models,mem_singleton]
  exact ⟨fun p => p.canonical (p.base_extra pk),fun e => e.symm ▸ canonical_good k⟩

noncomputable def weight (k : ℕ) (a b : A) (S : Finset ℤ) :=
  a ^ extra k S * b ^ (width k-extra k S)

noncomputable def poly (k : ℕ) (a b : A) := ∑ S ∈ models k, weight k a b S

theorem poly_base (a b : A) (pk : k < 2) : poly k a b=1 := by
  rw [poly,models_base pk,sum_singleton,weight,(canonical_good k).base_extra pk]
  have e : width k=0 := by unfold width;omega
  rw [e,Nat.sub_zero,pow_zero,pow_zero,mul_one]

theorem split_sum (f : Finset ℤ → A) (pk : 2 ≤ k) :
    ∑ S ∈ models k, f S =
    ∑ R ∈ models (smaller k), ∑ C ∈ (room k (stem k R)).powerset, f (build k R C) := by
  rw [sum_sigma']
  refine sum_bij' (fun S _ => ⟨root k S,chosen k S⟩)
    (fun p _ => build k p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro S h
    have v := mem_models.mp h
    rw [mem_sigma]
    exact ⟨mem_models.mpr (v.root_good (by omega)),mem_powerset.mpr (v.choices pk)⟩
  · intro p h
    obtain ⟨r,c⟩ := mem_sigma.mp h
    exact mem_models.mpr (build_spec pk (mem_models.mp r) (mem_powerset.mp c)).1
  · exact fun S h => (mem_models.mp h).rebuild pk
  · rintro ⟨R,C⟩ h
    obtain ⟨r,c⟩ := mem_sigma.mp h
    obtain ⟨_,u,v⟩ := build_spec pk (mem_models.mp r) (mem_powerset.mp c)
    change (⟨root k (build k R C), chosen k (build k R C)⟩ :
      Σ _ : Finset ℤ, Finset ℤ)=⟨R,C⟩
    change root k (build k R C) = R at u
    change chosen k (build k R C) = C at v
    rw [u,v]
  exact fun _ h => congrArg f ((mem_models.mp h).rebuild pk).symm

theorem fiber_sum (a b : A) (pk : 2 ≤ k) (p : Good (smaller k) R) :
    ∑ C ∈ (room k (stem k R)).powerset, weight k a b (build k R C) =
      (a+b)^(width k-width (smaller k)) * weight (smaller k) a (a+b) R := by
  let U := room k (stem k R)
  have h := p.remaining pk
  change U.card + extra (smaller k) R = width k at h
  have w := p.extra_le
  have t : width (smaller k) ≤ width k := by unfold width smaller;omega
  calc
    _ = ∑ C ∈ U.powerset, a^extra (smaller k) R * (b^C.card * a^(U.card-C.card)) := by
      apply sum_congr rfl
      intro C g
      have c := mem_powerset.mp g
      have l : C.card ≤ U.card := card_le_card c
      have e := build_extra pk p c
      rw [weight,show width k-extra k (build k R C)=C.card by omega,
        show extra k (build k R C)=extra (smaller k) R + (U.card-C.card) by omega,pow_add]
      ac_rfl
    _ = a^extra (smaller k) R * (a+b)^U.card := by
      rw [← mul_sum,sum_pow_mul_eq_add_pow,add_comm b a]
    _ = _ := by
      have eq : U.card=(width k-width (smaller k))+(width (smaller k)-extra (smaller k) R) := by
        omega
      rw [eq,pow_add,weight]
      ac_rfl

theorem poly_rec (a b : A) (pk : 2 ≤ k) :
    poly k a b = (a+b)^(width k-width (smaller k)) * poly (smaller k) a (a+b) := by
  rw [poly,split_sum _ pk,poly,mul_sum]
  exact sum_congr rfl fun _ p => fiber_sum a b pk (mem_models.mp p)

theorem cardinal (k : ℕ) : (models k).card=poly k (1:ℕ) 1 := by
  simp [poly,weight]

end Greedy.Pairs
