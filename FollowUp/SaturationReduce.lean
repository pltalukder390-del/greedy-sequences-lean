module

public import FollowUp.SpacingBits
public import FollowUp.SaturationData

/-!
# Balanced Boolean and bitwise reductions over finite index intervals
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def combine (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => g i
  | d+1, i => combine g d i ||| combine g d (i+2^d)

def allTrue (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => g i
  | d+1, i => allTrue g d i && allTrue g d (i+2^d)

theorem combined_bit (g : ℕ → ℕ) (d i z : ℕ) :
    (combine g d i).testBit z = true ↔
      ∃ j : ℕ, i ≤ j ∧ j < i+2^d ∧ (g j).testBit z = true := by
  induction d generalizing i with
  | zero =>
    rw [combine,pow_zero]
    refine ⟨fun h => ⟨i,le_rfl,by omega,h⟩,?_⟩
    rintro ⟨j,l,r,h⟩
    rwa [show i=j by omega]
  | succ d ih =>
    rw [combine,Nat.testBit_or,Bool.or_eq_true,ih,ih,pow_succ]
    constructor
    · rintro (⟨j,l,r,h⟩|⟨j,l,r,h⟩) <;> exact ⟨j,by omega,by omega,h⟩
    rintro ⟨j,l,r,h⟩
    rcases lt_or_ge j (i+2^d) with s|s
    · exact .inl ⟨j,l,s,h⟩
    exact .inr ⟨j,s,by omega,h⟩

theorem all_true (g : ℕ → Bool) (d i : ℕ) (h : allTrue g d i = true) :
    ∀ j : ℕ, i ≤ j → j < i+2^d → g j = true := by
  induction d generalizing i with
  | zero =>
    intro j l r
    rw [pow_zero] at r
    rw [show j=i by omega]
    exact h
  | succ d ih =>
    rw [allTrue,Bool.and_eq_true] at h
    intro j l r
    rw [pow_succ] at r
    rcases lt_or_ge j (i+2^d) with s|s
    · exact ih i h.1 j l s
    exact ih _ h.2 j s (by omega)

def marksBefore (L : List Form) (b : ℕ → ℤ) (n i : ℕ) :=
  if i < n then update b i L else 0

theorem global_bit (L : List Form) (b : ℕ → ℤ) {n d B : ℕ}
    (room : n ≤ 2^d) (ok : combine (marksBefore L b n) d 0 = B)
    {z : ℤ} (hz : 0 < z) :
    B.testBit z.toNat = true ↔
      ∃ F ∈ L, ∃ j : ℕ, j+F.d < n ∧ F.value b j = z := by
  rw [← ok,combined_bit]
  constructor
  · rintro ⟨i,_,_,t⟩
    unfold marksBefore at t
    split at t
    · obtain ⟨F,f,j,l,e⟩ := (update_bit hz _ _ i).mp t
      exact ⟨F,f,j,by omega,e⟩
    simp at t
  rintro ⟨F,f,j,l,e⟩
  refine ⟨j+F.d,by omega,by omega,?_⟩
  rw [marksBefore,ite_eq_left l,update_bit hz]
  exact ⟨F,f,j,rfl,e⟩

end Greedy.Saturation
