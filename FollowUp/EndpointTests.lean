module

public import FollowUp.EndpointWeighted
public import FollowUp.EndpointGrid
public import FollowUp.EndpointTrace

/-!
# Finite tests for the sharp additive term
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

def price (discount : Bool) (j : ℕ) : ℕ :=
  (if discount = true ∧ 72 ≤ j then 67 else 100) * up j

def allowance (discount : Bool) (x n : ℕ) : ℕ :=
  (if discount then 397416666666 else 1073000000000) +
  614650196400 * lower x (if discount then 144 else n) / unit

def trial (discount : Bool) (x n : ℕ) : Bool :=
  search (price discount) (allowance discount x n) 50 x (Icc x n)

def Small : Prop :=
  1000*upper 2 ≤ 694*unit ∧ 1000*upper 3 ≤ 1099*unit ∧
  (∀ n ∈ Icc 1 143, ∀ x ∈ Icc 1 n, (x=1 ∧ n=2) ∨ trial false x n = true) ∧
  (∀ x ∈ Icc 1 143, trial true x 143 = true)

instance : Decidable Small := by unfold Small; infer_instance

def pass (T W : Array ℤ) : Bool :=
  Table.accepts T && (W.size == 6144) && decide (Rules (Table.sheet T) (plot W)) && decide Small

def Verified : Prop := ∃ T W, pass T W = true

theorem obligations (cert : Verified) :
    ∃ T P, Sound (Table.sheet T) Table.margin ∧ Rules (Table.sheet T) P ∧ Small := by
  obtain ⟨T,W,h⟩ := cert
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨T,plot W,Table.sound h.1.1.1,h.1.2,h.2⟩

theorem base_certificate (cert : Verified) : Table.Valid := by
  obtain ⟨T,W,h⟩ := cert
  simp only [pass,Bool.and_eq_true] at h
  exact ⟨T,h.1.1.1⟩

theorem logs (h : Small) : Logs := by
  have a : 1000*(upper 2:ℝ) ≤ 694*(unit:ℝ) := by exact_mod_cast h.1
  have b : 1000*(upper 3:ℝ) ≤ 1099*(unit:ℝ) := by exact_mod_cast h.2.1
  have s := upper_logarithm (by decide : 1 ≤ 2)
  have t := upper_logarithm (by decide : 1 ≤ 3)
  norm_num only [unit,Nat.cast_ofNat] at a b s t
  constructor <;> linarith only [a,b,s,t]

theorem allowance_le {x n : ℕ} (px : 0 < x) (le : x ≤ n) (hi : n ≤ 144) :
    ((614650196400 * lower x n / unit : ℕ):ℝ) ≤
      614650196400 * Real.log ((n:ℝ)/x) := by
  have u : ((614650196400 * lower x n / unit : ℕ):ℝ) * unit ≤
      614650196400 * (lower x n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (614650196400 * lower x n) unit
  have l := lower_log px le hi
  norm_num only [unit,Nat.cast_ofNat] at u l ⊢
  linarith only [u,l]

end Greedy.Harmonic.EndPoint
