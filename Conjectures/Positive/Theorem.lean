module

public import Conjectures.Positive.Dominance
public import Conjectures.Progressions.Theorem

/-!
# Only (1,1) can be eventually periodic in the nonnegative class

This removes the pure Beatty-set hypothesis in Thanh's Remark 3.9.
We assume only that the first and last coefficients are nonzero, as in
Definition 1.1, and that at least two coefficient positions are present.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Positive
open Trap

variable {F : Form} {a : ℕ → ℤ} {t : ℕ} {q : ℤ}

def Ones (F : Form) : Prop := F.d = 1 ∧ F.c 0 = 1 ∧ F.last = 1

theorem pair (hd : F.d = 1) (g : ℕ → ℤ) (i : ℕ) :
    F.value g i = F.c 0*g i + F.last*g (i+1) := by
  simp [Form.value,Form.trial,hd]

private theorem small_gaps (p : Positive F) (run : F.Run a)
    (hd : F.d = 1) (eq : F.c 0 = F.last) (notOne : ¬ Ones F) :
    gapAt a 0 = 1 ∧ gapAt a 1 = 1 := by
  have last : 2 ≤ F.last := by
    have := p.last
    unfold Ones at notOne
    omega
  have big : 4 ≤ F.value a 0 := by
    rw [pair hd,eq,← mul_add]
    have := run.pos 0
    have := run.pos (0+1)
    exact (show (4:ℤ) = 2*2 by decide).le.trans (mul_le_mul last (by omega) (by omega) (by omega))
  have select (x : ℤ) (h1 : 0 < x) (h2 : x < 4) : Occurs a x := by
    by_contra none
    obtain ⟨i,hi⟩ := (p.holes run h1).mp none
    have := (p.ordered run).monotone (Nat.zero_le i)
    omega
  obtain ⟨i,hi⟩ := select 2 (by decide) (by decide)
  obtain ⟨j,hj⟩ := select 3 (by decide) (by decide)
  have e := p.first_term run
  have lt : 0 < i := run.inc.lt_iff_lt.mp (by omega)
  have lt' : i < j := run.inc.lt_iff_lt.mp (by omega)
  have := run.growth j
  rw [show i = 1 by omega] at hi
  rw [show j = 2 by omega] at hj
  norm_num [gapAt,hi,hj,e]

private theorem equal_pair (p : Positive F) (run : F.Run a) (hd : F.d = 1)
    (eq : F.c 0 = F.last) (notOne : ¬ Ones F)
    (same : ∀ i, gapAt (F.value a) (i+t) = gapAt (F.value a) i) :
    ∀ i, gapAt a (i+t) = gapAt a i := by
  have two (i : ℕ) :
      gapAt a (i+t)+gapAt a (i+1+t) = gapAt a i+gapAt a (i+1) := by
    have e := same i
    rw [gap_value,gap_value,pair hd,pair hd,eq,← mul_add,← mul_add,
      show i+t+1 = i+1+t by omega] at e
    exact mul_left_cancel₀ p.last.ne' e
  intro i
  induction i with
  | zero =>
    obtain ⟨e₀,e₁⟩ := p.small_gaps run hd eq notOne
    have z := two 0
    rw [show 0+1 = 1 by decide] at z
    have := (p.gap_bounds run (0+t)).1
    have := (p.gap_bounds run (1+t)).1
    omega
  | succ i ih =>
    have := two i
    omega

theorem necessary (p : Positive F) (run : F.Run a) (per : PeriodicGaps a) :
    Ones F := by
  classical
  by_contra notOne
  let cand (k : ℕ) := 0 < k ∧ ∃ q : ℤ, 0 < q ∧ Shift a 0 k q
  have existsCand : ∃ k, cand k := by
    obtain ⟨j,k,q,hk,hq,s⟩ := shift_of_gaps run.inc per
    exact ⟨k,hk,q,hq,p.pure_shift run s hq⟩
  obtain ⟨hk,q,hq,s⟩ := Nat.find_spec existsCand
  obtain ⟨t,ht,smaller,holes⟩ := p.shorter run s hq
  have same (i : ℕ) : gapAt (F.value a) (i+t) = gapAt (F.value a) i := by
    rw [gapAt,gapAt,show i+t+1 = i+1+t by omega,holes _ (Nat.zero_le _),
      holes _ (Nat.zero_le _)]
    omega
  have gaps (i : ℕ) : gapAt a (i+t) = gapAt a i := by
    rcases p.mass_bound run hk s hq with dom|⟨hd,eq⟩
    · exact p.dominant_equal run dom (same i)
    exact p.equal_pair run hd eq notOne same i
  apply Nat.find_min existsCand smaller
  refine ⟨ht,a t-a 0,sub_pos.mpr (run.inc ht),?_⟩
  intro i _
  induction i with
  | zero => rw [zero_add]; omega
  | succ i ih =>
    have := gaps i
    unfold gapAt at this
    rw [show i+1+t = i+t+1 by omega]
    omega

/-- The reverse direction reduces to the exact binary deviation bound
at distance 1. No constraints on unused coefficients beyond d are needed. -/
theorem ones_formula (one : Ones F) (h : F.Run a) (i : ℕ) :
    a i = (3*(i:ℤ)+2)/2 := by
  obtain ⟨hd,c₀,c₁⟩ := one
  let P := AP.two 1 le_rfl
  have wd : P.form.d = F.d := hd.symm
  have trial (k : ℕ) (x : ℤ) : P.form.trial a k x = F.trial a k x := by
    have hp : P.form.d = 1 := rfl
    have pc : P.form.c 0 = 1 := rfl
    have pl : P.form.last = 1 := rfl
    rw [Form.trial,Form.trial,hp,hd,sum_range_one,sum_range_one,pc,pl,c₀,c₁]
  have legal (k : ℕ) (x : ℤ) : P.form.Legal a k x ↔ F.Legal a k x := by
    simp only [Form.Legal,Form.value,trial,wd]
  have h' : P.form.Run a := by
    refine ⟨by simpa only [wd] using h.init,h.first,h.inc,fun k => ?_,?_⟩
    · rw [legal,wd]
      exact h.accepts k
    intro k x lo ok
    rw [wd] at lo ⊢
    exact h.least k x lo ((legal k x).mp ok)
  obtain ⟨Δ,_,formula,bounds,_⟩ := (AP.conjecture_1_21 1 le_rfl).2 a h'
  have f := formula (i+1) (by omega)
  have d := bounds (i+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,show 3*((i:ℤ)+1)-1 = 3*i+2 by ring] at f
  norm_num at d
  omega

theorem classification (p : Positive F) (run : F.Run a) :
    PeriodicGaps a ↔ F.d = 1 ∧ F.c 0 = 1 ∧ F.last = 1 := by
  refine ⟨p.necessary run,fun one => ?_⟩
  apply gaps_of_shift (j := 0) (h := 2) (q := 3) (by decide)
  intro i _
  rw [ones_formula one run,ones_formula one run]
  omega

/-- Including the existence assertion for the run. -/
theorem nonnegative_periodicity (p : Positive F) :
    (∃! a, F.Run a) ∧ ((∃ a, F.Run a ∧ PeriodicGaps a) ↔ Ones F) := by
  exact ⟨⟨_,p.survives,fun _ h => h.unique p.survives⟩,
    fun ⟨_,h,per⟩ => p.necessary h per,
    fun one => ⟨_,p.survives,(p.classification p.survives).mpr one⟩⟩

end Greedy.Positive
