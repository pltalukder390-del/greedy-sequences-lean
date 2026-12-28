module

public import Conjectures.Nonpositive.Active
public import Conjectures.Unit.Periodic

/-!
# Zero coefficient sum: a relative gap criterion

If C d times each gap is eventually bounded by its starting value,
all trials up to the accepted candidate lie at or behind the current
term, and so do all previous outputs. In this regime every failed trial
hits an old term. We call such a step quiet.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Form

def Quiet (F : Form) (a : ℕ → ℤ) (k : ℕ) : Prop :=
  (∀ i < k, F.value a i ≤ a (k+F.d-1)) ∧
    ∀ x, a (k+F.d-1) < x → x ≤ a (k+F.d) → F.trial a k x ≤ a (k+F.d-1)

def Relative (F : Form) (a : ℕ → ℤ) : Prop :=
  ∃ N : ℕ, ∀ i ≥ N, F.cost*F.d * (a (i+1)-a i) ≤ a i

variable {F : Form} {a : ℕ → ℤ} {k N : ℕ}

theorem zero_len (hs : F.slope = 0) : 0 < F.d := by
  by_contra! he
  have hd : F.d = 0 := by omega
  have := F.last_ne
  simp [slope,hd,this] at hs

theorem relative_low (h : F.Run a) (hs : F.slope = 0)
    (recent : ∀ i ≥ N, F.cost*F.d * (a (i+1)-a i) ≤ a i) (hk : N ≤ k)
    {x : ℤ} (lo : a (k+F.d-1) < x) (hi : x ≤ a (k+F.d)) :
    F.trial a k x ≤ a (k+F.d-1) := by
  let p := a (k+F.d-1)
  have hd := zero_len hs
  have low : a k ≤ x := (h.inc.monotone (show k ≤ k+F.d-1 by omega)).trans lo.le
  have hv := (abs_le.mp (trial_error (F := F) h.inc k x low
    (fun i hi => (h.inc.monotone (show k+i ≤ k+F.d-1 by omega)).trans lo.le))).2
  rw [hs,zero_mul,sub_zero] at hv
  have hu := mul_le_mul_of_nonneg_left (show x-a k ≤ a (k+F.d)-a k by omega) F.cost_nonneg
  have hb : F.cost*(a (k+F.d)-a k) ≤ p := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < F.d by omega)
    have ht : F.cost*F.d * a (k+F.d) - F.cost*F.d * a k ≤ (F.d:ℤ)*p := by
      apply rise (p := fun i => F.cost*F.d * a i)
      intro j hj hj'
      rw [← mul_sub]
      exact (recent j (by omega)).trans (h.inc.monotone (by omega))
    linarith
  exact hv.trans (hu.trans hb)

theorem quiet_of_relative (h : F.Run a) (hs : F.slope = 0) (hr : F.Relative a) :
    ∃ T : ℕ, ∀ k ≥ T, F.Quiet a k := by
  obtain ⟨n,hn⟩ := hr
  have hd := zero_len hs
  refine ⟨n + (F.cost * a (n+F.d)).toNat, fun k hk => ⟨?_,?_⟩⟩
  · intro i hi
    by_cases he : n ≤ i
    · have ht := relative_low h hs hn he (h.inc (show i+F.d-1 < i+F.d by omega)) le_rfl
      exact ht.trans (h.inc.monotone (by omega))
    have hv := (abs_le.mp (value_error (F := F) h.inc i)).2
    rw [hs,zero_mul,sub_zero] at hv
    have := h.inc.monotone (show i+F.d ≤ n+F.d by omega)
    have := h.pos i
    have := h.growth (k+F.d-1)
    have hmul := mul_le_mul_of_nonneg_left
      (show a (i+F.d)-a i ≤ a (n+F.d) by omega) F.cost_nonneg
    omega
  · exact fun _ lo hi => relative_low h hs hn (by omega) lo hi

theorem Quiet.rejected (h : F.Run a) (hq : F.Quiet a k) (hd : 0 < F.d)
    {x : ℤ} (lo : a (k+F.d-1) < x) (hi : x < a (k+F.d)) :
    Occurs a (F.trial a k x) := by
  by_contra bad
  have ok : F.Legal a k x :=
    ⟨fun i hi' => ((hq.1 i hi').trans_lt lo).ne,((hq.2 x lo hi.le).trans_lt lo).ne,
      fun i _ he => bad ⟨i,he.symm⟩⟩
  have := h.least k x (by rw [ite_eq_right (by omega : k+F.d ≠ 0)]; exact lo) ok
  omega

end Greedy.Form
