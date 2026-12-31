module

public import FollowUp.SpacingPrefix

/-!
# A bit table for incremental checks of completed windows
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

def update (b : ℕ → ℤ) (i : ℕ) : List Form → ℕ
  | [] => 0
  | F :: L => (if F.d ≤ i then 2^(F.value b (i-F.d)).toNat else 0) ||| update b i L

def Recorded (L : List Form) (b : ℕ → ℤ) (T : ℕ → ℕ) (n : ℕ) :=
  T 0 = 0 ∧ ∀ i < n, T (i+1) = T i ||| update b i L

instance (L : List Form) (b : ℕ → ℤ) (T : ℕ → ℕ) (n : ℕ) :
    Decidable (Recorded L b T n) := by
  unfold Recorded
  infer_instance

variable {L : List Form} {b : ℕ → ℤ} {T : ℕ → ℕ} {n : ℕ} {z : ℤ}

theorem update_bit (hz : 0 < z) (L : List Form) (b : ℕ → ℤ) (i : ℕ) :
    (update b i L).testBit z.toNat = true ↔
      ∃ F ∈ L, ∃ j : ℕ, j+F.d = i ∧ F.value b j = z := by
  induction L with
  | nil => simp [update]
  | cons F L ih =>
    rw [update,Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    apply or_congr_left
    by_cases h : F.d ≤ i
    · rw [ite_eq_left h,Nat.testBit_two_pow,decide_eq_true_eq]
      exact ⟨fun e => ⟨i-F.d,by omega,by omega⟩,by
        rintro ⟨j,hj,v⟩
        rw [show i-F.d = j by omega,v]⟩
    rw [ite_eq_right h]
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff,not_exists]
    intro j e
    omega

theorem Recorded.bit (t : Recorded L b T n) (i : ℕ) (hi : i ≤ n) (hz : 0 < z) :
    (T i).testBit z.toNat = true ↔
      ∃ F ∈ L, ∃ j : ℕ, j+F.d < i ∧ F.value b j = z := by
  induction i with
  | zero => simp [t.1]
  | succ i ih =>
    rw [t.2 i hi,Nat.testBit_or,Bool.or_eq_true,ih (by omega),update_bit hz]
    constructor
    · rintro (⟨F,m,j,h,e⟩|⟨F,m,j,h,e⟩) <;> exact ⟨F,m,j,by omega,e⟩
    rintro ⟨F,m,j,h,e⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|l
    · exact Or.inl ⟨F,m,j,l,e⟩
    exact Or.inr ⟨F,m,j,l,e⟩

theorem Recorded.clear (t : Recorded L b T n) (i : ℕ) (hi : i ≤ n) (hz : 0 < z) :
    Clear L b i z ↔ (T i).testBit z.toNat = false := by
  rw [clear_iff,← Bool.not_eq_true,t.bit i hi hz]
  simp [Fresh]


def Checked (b : ℕ → ℤ) (T : ℕ → ℕ) (n : ℕ) :=
  b 0 = 1 ∧ ∀ i < n,
    0 < b i ∧ b i < b (i+1) ∧ (T (i+1)).testBit (b (i+1)).toNat = false ∧
    ∀ s < (b (i+1)-b i).toNat, 0 < s → (T (i+1)).testBit (b i+s).toNat = true

instance (b : ℕ → ℤ) (T : ℕ → ℕ) (n : ℕ) : Decidable (Checked b T n) := by
  unfold Checked
  infer_instance

theorem tested_of_bits (t : Recorded L b T n) (c : Checked b T n) :
    Tested L b n := by
  refine ⟨c.1,?_⟩
  intro i hi
  obtain ⟨p,l,h,m⟩ := c.2 i hi
  refine ⟨l,(t.clear (i+1) hi (p.trans l)).mpr h,?_⟩
  intro s hs hp
  rw [t.clear (i+1) hi (by omega),m s hs hp]
  decide

def tape (v : List ℕ) (i : ℕ) : ℕ := v[i]?.getD 0

end Greedy.Spacing
