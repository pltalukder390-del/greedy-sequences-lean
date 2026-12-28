module

public import Conjectures.Nonpositive.Certificate

/-!
# Executable certificate checker

A single stored prefix of m+d terms is enough. Failure at a proposed
pair of endpoints says nothing about other pairs.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Form

instance quietDecidable (F : Form) (a : ℕ → ℤ) (k : ℕ) :
    Decidable (F.Quiet a k) := by
  unfold Quiet
  have dec : Decidable (∀ x, a (k+F.d-1) < x → x ≤ a (k+F.d) →
      F.trial a k x ≤ a (k+F.d-1)) :=
    decidable_of_iff (∀ x ∈ Ioc (a (k+F.d-1)) (a (k+F.d)),
      F.trial a k x ≤ a (k+F.d-1)) (by simp [and_imp])
  infer_instance

instance certDecidable (F : Form) (a : ℕ → ℤ) (n m : ℕ) : Decidable (F.Cert a n m) := by
  unfold Cert Matches
  infer_instance

def checkZero (F : Form) (n m : ℕ) : Bool :=
  let xs := F.table (m+F.d)
  decide (F.slope = 0 ∧ F.Cert (lookup xs) n m)

variable {F : Form} {a b : ℕ → ℤ} {n m : ℕ}

theorem Cert.transfer (hd : 0 < F.d) (cert : F.Cert a n m)
    (same : ∀ i < m+F.d, a i = b i) : F.Cert b n m := by
  obtain ⟨lt,ok,quiet,he⟩ := cert
  have eq (k : ℕ) (hk : k < m) (x : ℤ) : F.trial a k x = F.trial b k x := by
    unfold trial
    congr 1
    exact sum_congr rfl (fun j hj => by rw [same _ (by have := mem_range.mp hj; omega)])
  refine ⟨lt,fun i hi => ?_,fun i hi' hi => ?_,fun j hj => ?_⟩
  · rw [← same _ (by omega)]
    exact (ok i hi).transfer (fun _ hu => same _ (by omega))
  · obtain ⟨q₁,q₂⟩ := quiet i hi' hi
    unfold Quiet
    rw [← same (i+F.d-1) (by omega),← same (i+F.d) (by omega)]
    refine ⟨fun j hj => ?_,fun x hx hx' => ?_⟩
    · rw [value,← eq j (by omega),← same _ (by omega)]
      exact q₁ _ hj
    rw [← eq i hi']
    exact q₂ _ hx hx'
  · rw [← same (m+j) (by omega),← same (n+j) (by omega),
      ← same m (by omega),← same n (by omega)]
    exact he j hj

theorem checkZero_spec : F.checkZero n m = true ↔ F.slope = 0 ∧ F.Cert F.compute n m := by
  unfold checkZero
  dsimp only
  rw [decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2.transfer (zero_len h.1) (fun _ hi => F.history_eq hi)⟩,
    fun h => ⟨h.1,h.2.transfer (zero_len h.1) (fun _ hi => (F.history_eq hi).symm)⟩⟩

theorem checkZero_sound (h : F.checkZero n m = true) :
    n < m ∧ F.Run F.compute ∧
      ∀ i ≥ n, F.compute (i+(m-n)+1)-F.compute (i+(m-n)) = F.compute (i+1)-F.compute i := by
  obtain ⟨hs,hc⟩ := checkZero_spec.mp h
  exact ⟨hc.1,hc.sound F.compute_path hs⟩

theorem checkZero_iff (hs : F.slope = 0) :
    (∃ n m, F.checkZero n m = true) ↔ ∃ a, F.Run a ∧ DensityCauchy a := by
  constructor
  · rintro ⟨n,m,h⟩
    obtain ⟨lt,run,per⟩ := checkZero_sound h
    exact ⟨_,run,(density_iff_periodic_zero run hs).mpr ⟨n,m-n,by omega,per⟩⟩
  rintro ⟨a,h,hd⟩
  obtain ⟨n,m,hc⟩ := Cert.complete h hs ((density_iff_periodic_zero h hs).mp hd)
  rw [h.eq_compute] at hc
  exact ⟨n,m,checkZero_spec.mpr ⟨hs,hc⟩⟩

end Greedy.Form
