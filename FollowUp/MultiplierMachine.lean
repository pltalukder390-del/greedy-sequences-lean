module

public import FollowUp.Classification

/-!
# Three states recognize all positive preserving multipliers

With b=2t, a terminal zero leaves the answer unchanged. A nonzero
digit r resets it to the test "odd and not coprime to t", except
that an initial 1 also passes. This applies to composite radices.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Dilations
open Spectral
variable {t : ℕ}

def Good (t r : ℕ) : Prop := r%2 = 1 ∧ ¬ r.Coprime t

instance (t r : ℕ) : Decidable (Good t r) := by unfold Good; infer_instance

theorem zero_bad (ht : 2 ≤ t) : ¬ Admissible t 0 := by
  rintro ⟨e,d,eq,ok⟩
  have pd : 0 < d := by rcases ok with rfl|⟨odd,_⟩ <;> omega
  have := base_lb ht
  have pos : 0 < radix t^e*d := by positivity
  omega

theorem strip_zero (ht : 2 ≤ t) (n : ℕ) :
    Admissible t (radix t*n) ↔ Admissible t n := by
  by_cases hn : n = 0
  · rw [hn,mul_zero]
  have := base_lb ht
  have pos : 0 < n := by omega
  have h := exists_run ht
  rw [← stable_iff h (by positivity),← stable_iff h pos,scale_iff h]

theorem good_period (t n r : ℕ) : Good t (radix t*n+r) ↔ Good t r := by
  unfold Good
  have mod : (radix t*n+r)%2 = r%2 := by
    rw [radix,mul_assoc,Nat.mul_add_mod]
  rw [mod,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
    show radix t*n = t*(2*n) by unfold radix; ring,Nat.gcd_mul_left_add_left]

theorem last_nonzero (ht : 2 ≤ t) (n : ℕ) {r : ℕ} (hr : 0 < r) (lt : r < radix t) :
    Admissible t (radix t*n+r) ↔ (n = 0 ∧ r = 1) ∨ Good t r := by
  have hb := base_lb ht
  have small : radix t*n+r = 1 ↔ n = 0 ∧ r = 1 := by
    have := Nat.mul_le_mul_right n hb
    constructor
    · intro e
      have nz : n = 0 := by omega
      rw [nz,mul_zero] at e
      omega
    rintro ⟨rfl,rfl⟩
    simp
  rw [← good_period t n r,← small]
  constructor
  · rintro ⟨e,d,eq,ok⟩
    have z : e = 0 := by
      by_contra ne
      have dl : radix t ∣ radix t*n+r := by
        rw [eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ ne) _
      have := Nat.le_of_dvd hr ((Nat.dvd_add_right (Nat.dvd_mul_right _ _)).mp dl)
      omega
    rw [z,pow_zero,one_mul] at eq
    rwa [eq]
  exact fun ok => ⟨0,_,by rw [pow_zero,one_mul],ok⟩

/-- State 0 denotes the zero prefix, 1 an accepted positive prefix,
and 2 any other positive prefix. -/
def transition (t : ℕ) (s : Fin 3) (r : ℕ) : Fin 3 :=
  if r = 0 then s else if (s = 0 ∧ r = 1) ∨ Good t r then 1 else 2

def recognizer (t : ℕ) : DFA (Fin (radix t)) (Fin 3) where
  start := 0
  step s r := transition t s r.val
  accept := {s | s = 1}

noncomputable def summary (t n : ℕ) : Fin 3 := by
  classical
  exact if n = 0 then 0 else if Admissible t n then 1 else 2

theorem summary_zero (t n : ℕ) : summary t n = 0 ↔ n = 0 := by
  unfold summary
  split_ifs <;> simp_all

theorem summary_one (ht : 2 ≤ t) (n : ℕ) : summary t n = 1 ↔ Admissible t n := by
  by_cases z : n = 0
  · subst n
    simp [summary,zero_bad ht]
  unfold summary
  rw [ite_eq_right z]
  split <;> simp_all

theorem summary_step (ht : 2 ≤ t) (n r : ℕ) (lt : r < radix t) :
    transition t (summary t n) r = summary t (radix t*n+r) := by
  have hb := base_lb ht
  by_cases rz : r = 0
  · subst r
    rw [transition,ite_eq_left rfl,add_zero]
    by_cases z : n = 0
    · rw [z,mul_zero]
    have nn : radix t*n ≠ 0 := Nat.mul_ne_zero (by omega) z
    unfold summary
    rw [ite_eq_right z,ite_eq_right nn]
    have equiv := strip_zero ht n
    split_ifs <;> tauto
  have pos : 0 < r := by omega
  rw [transition,ite_eq_right rz]
  have equiv : (summary t n = 0 ∧ r = 1 ∨ Good t r) ↔ Admissible t (radix t*n+r) := by
    rw [summary_zero,last_nonzero ht n pos lt]
  generalize summary t n = s at *
  unfold summary
  rw [ite_eq_right (by omega : radix t*n+r ≠ 0)]
  split_ifs <;> tauto

theorem read_summary (ht : 2 ≤ t) (ds : List (Fin (radix t))) :
    (recognizer t).eval ds = summary t (readDigits ds) := by
  induction ds using List.reverseRecOn with
  | nil => simp [DFA.eval,DFA.evalFrom,recognizer,summary,readDigits]
  | append_singleton ds r ih =>
    rw [DFA.eval_append_singleton,ih,readDigits_append]
    exact summary_step ht _ _ r.isLt

theorem recognizes_multiplier (ht : 2 ≤ t) (ds : List (Fin (radix t))) :
    ds ∈ (recognizer t).accepts ↔ Admissible t (readDigits ds) := by
  rw [DFA.mem_accepts,read_summary ht]
  exact summary_one ht _

theorem multiplier_minimal (ht : 2 ≤ t) :
    (∀ s, ∃ ds, (recognizer t).eval ds = s) ∧
    ∀ s z, s ≠ z → ∃ ds, ¬ ((recognizer t).evalFrom s ds ∈ (recognizer t).accept ↔
      (recognizer t).evalFrom z ds ∈ (recognizer t).accept) := by
  have := base_lb ht
  let one : Fin (radix t) := ⟨1,by omega⟩
  let two : Fin (radix t) := ⟨2,by omega⟩
  have from0 : transition t 0 1 = 1 := by simp [transition]
  have from2 : transition t 2 1 = 2 := by simp [transition,Good]
  constructor
  · intro s
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl|rfl|rfl
    · exact ⟨[],rfl⟩
    · exact ⟨[one],from0⟩
    exact ⟨[two],by simp [DFA.eval,DFA.evalFrom,recognizer,two,transition,Good]⟩
  intro s z ne
  by_cases sep : ¬ (s = 1 ↔ z = 1)
  · exact ⟨[],sep⟩
  refine ⟨[one],?_⟩
  change ¬ (transition t s 1 = 1 ↔ transition t z 1 = 1)
  rcases (show (s = 0 ∧ z = 2) ∨ (s = 2 ∧ z = 0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [from0,from2]

end Greedy.Dilations
