module

public import FollowUp.ThirdsForms
public import FollowUp.SuccessiveAlignment

/-!
# Comparing weighted windows on increasing inputs

Suffix sums of the coefficients test domination on every nonnegative
nondecreasing input. The first moment and the coefficient sum give
the minimum of a linear form on strictly increasing positive inputs.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Weighted
open Several Thirds Finset

def mass (F : Form) (k : ℕ) := score F (fun i => if k ≤ i then 1 else 0)
def moment (F : Form) := score F (fun i => i)
def origin (F : Form) := score F (fun i => i+1)
def At (F : Form) (b : ℤ → ℤ) (k : ℤ) := score F (fun i => b (k+i))
def Produces (F : Form) (b : ℤ → ℤ) (x : ℤ) := ∃ i, At F b i=x

variable {F G : Form} {v w : ℕ → ℤ} {c : ℤ}

theorem score_add (F : Form) (v w : ℕ → ℤ) :
    score F (fun i => v i+w i) = score F v + score F w := by
  simp only [score,mul_add,sum_add_distrib]
  ring

theorem score_const (F : Form) (c : ℤ) : score F (fun _ => c) = F.slope*c := by
  rw [score,Form.slope,add_mul,sum_mul]

theorem score_mul (F : Form) (v : ℕ → ℤ) (c : ℤ) :
    score F (fun i => v i*c) = score F v * c := by
  rw [score,score,add_mul,sum_mul]
  simp only [mul_assoc]

theorem score_same (h : ∀ i ≤ F.d, v i = w i) : score F v=score F w := by
  rw [score,score,h _ le_rfl]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h _ (mem_range.mp hi).le]

theorem score_mono (p : Rule F) (h : ∀ i ≤ F.d, v i ≤ w i) : score F v ≤ score F w := by
  apply add_le_add _ (mul_le_mul_of_nonneg_left (h _ le_rfl) p.last.le)
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (h _ (mem_range.mp hi).le) (p.nonnegative i (mem_range.mp hi))

theorem score_zero (wide : 0 < F.d) (x : ℤ) :
    score F (fun i => if i=0 then x else 0) = F.c 0*x := by
  simp [score,mul_ite,wide,wide.ne']

theorem change_first (wide : 0 < F.d) (h : ∀ i, 0 < i → v i = w i) :
    score F v - score F w = F.c 0*(v 0-w 0) := by
  have eq : v = fun i => w i + if i=0 then v 0-w 0 else 0 := by
    funext i
    by_cases u : i=0
    · simp [u]
    simp [u,h i (by omega)]
  have u := score_add F w (fun i => if i=0 then v 0-w 0 else 0)
  rw [← eq,score_zero wide] at u
  omega

theorem origin_eq (F : Form) : origin F = moment F+F.slope := by
  rw [origin,score_add,score_const,mul_one,moment]

theorem mass_zero (F : Form) : mass F 0=F.slope := by
  simp only [mass,Nat.zero_le,ite_true,score_const,mul_one]

theorem mass_high (F : Form) {k : ℕ} (h : F.d < k) : mass F k=0 := by
  unfold mass
  rw [score_same (w := fun _ => 0) (by intro i hi; exact ite_eq_right (by omega)),
    score_const,mul_zero]

def cut (v : ℕ → ℤ) (n i : ℕ) := v (min i n)

theorem cut_step (F : Form) (v : ℕ → ℤ) (n : ℕ) :
    score F (cut v (n+1)) = score F (cut v n) + mass F (n+1)*(v (n+1)-v n) := by
  rw [mass,← score_mul,← score_add]
  apply congrArg (score F)
  funext i
  unfold cut
  by_cases h : n+1 ≤ i
  · rw [ite_eq_left h,min_eq_right h,min_eq_right (by omega : n ≤ i)]
    ring
  rw [ite_eq_right h,min_eq_left (by omega : i ≤ n+1),min_eq_left (by omega : i ≤ n)]
  ring

theorem dominate (m : ∀ k, mass F k ≤ mass G k) (p : 0 ≤ v 0) (inc : Monotone v) :
    score F v ≤ score G v := by
  have h (n : ℕ) : score F (cut v n) ≤ score G (cut v n) := by
    induction n with
    | zero =>
      have u := m 0
      rw [mass_zero,mass_zero] at u
      have t : cut v 0 = fun _ => v 0 := by funext i; simp [cut]
      rw [t,score_const,score_const]
      exact mul_le_mul_of_nonneg_right u p
    | succ n ih =>
      rw [cut_step,cut_step]
      exact add_le_add ih (mul_le_mul_of_nonneg_right (m _)
        (sub_nonneg.mpr (inc (Nat.le_succ n))))
  have eq (T : Form) (n : ℕ) (a : T.d ≤ n) : score T (cut v n)=score T v :=
    score_same fun i hi => by rw [cut,min_eq_left (hi.trans a)]
  have u := h (max F.d G.d)
  rwa [eq _ _ (le_max_left ..),eq _ _ (le_max_right ..)] at u

theorem finite_test :
    (∀ k, mass F k ≤ mass G k) ↔
      ∀ k ∈ range (max F.d G.d + 1), mass F k ≤ mass G k := by
  refine ⟨fun h k _ => h k,?_⟩
  intro h k
  by_cases p : k ≤ max F.d G.d
  · exact h k (mem_range.mpr (by omega))
  rw [mass_high _ (by omega),mass_high _ (by omega)]

end Greedy.Weighted
