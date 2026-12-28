module

public import Conjectures.Traps.Balance
public import Conjectures.Greedy.Survival

/-!
# Finite certificates for entering a periodic set

Test the actual greedy steps up to M. Afterwards every trial between the
previous term and the proposed term must overshoot its input. Checking
this on one period suffices. The residue condition then certifies minimality.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Trap
open Finset

def High (F : Form) (a : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ x ∈ Ioc (a (k+F.d-1)) (a (k+F.d)), x < F.trial a k x

instance (F : Form) (a : ℕ → ℤ) (k : ℕ) : Decidable (High F a k) := by
  unfold High
  infer_instance

def Early (F : Form) (a : ℕ → ℤ) (k : ℕ) : Prop :=
  F.Legal a k (a (k+F.d)) ∧ ∀ x ∈ Ioo (Form.previous a (k+F.d)) (a (k+F.d)), ¬ F.Legal a k x

instance (F : Form) (a : ℕ → ℤ) (k : ℕ) : Decidable (Early F a k) := by
  unfold Early
  infer_instance

def Checks (F : Form) (a : ℕ → ℤ) (j h : ℕ) (q : ℤ) (M : ℕ) : Prop :=
  2 ≤ F.slope ∧ 0 < h ∧ 0 < q ∧ j+h ≤ M ∧
  (∀ i < F.d, a i = (i:ℤ)+1) ∧ 0 < a 0 ∧
  (∀ i < j+h, a i < a (i+1)) ∧
  (∀ k < M, Early F a k) ∧
  (∀ i < j+h, F.value a i ≤ a (M+F.d-1)) ∧
  (∀ r < h, High F a (M+r)) ∧
  test F a j h q = true

instance (F : Form) (a : ℕ → ℤ) (j h : ℕ) (q : ℤ) (M : ℕ) :
    Decidable (Checks F a j h q M) := by
  unfold Checks
  infer_instance

variable {F : Form} {a : ℕ → ℤ} {j h M k : ℕ} {q x : ℤ}

theorem Shift.strict (s : Shift a j h q) (hh : 0 < h)
    (lt : ∀ i < j+h, a i < a (i+1)) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < j+h
    · exact lt i hi
    have lo : j ≤ i-h := by omega
    have step := ih (i-h) (by omega)
    have p := s _ lo
    have r := s (i-h+1) (by omega)
    rw [show i-h+h = i by omega] at p
    rw [show i-h+1+h = i+1 by omega] at r
    omega

theorem Shift.residue (s : Shift a j h q) (hh : 0 < h) (hk : j ≤ k) :
    Residues a j h q (a k) := by
  let r := (k-j)%h
  let t := (k-j)/h
  have eq : k = j+r+h*t := by have : r+h*t = k-j := Nat.mod_add_div _ _; omega
  exact ⟨r,Nat.mod_lt _ hh,by rw [eq,s.iterate (by omega),Int.add_mul_emod_self_left]⟩

theorem Shift.hit (s : Shift a j h q) (hq : 0 < q)
    (hx : Residues a j h q x) (far : ∀ i < j+h, a i ≤ x) : Occurs a x := by
  obtain ⟨r,hr,eq⟩ := hx
  have zero := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq
  have mul := Int.emod_add_mul_ediv (x-a (j+r)) q
  have pos := Int.ediv_nonneg (sub_nonneg.mpr (far (j+r) (by omega))) hq.le
  refine ⟨j+r+h*((x-a (j+r))/q).toNat,?_⟩
  rw [s.iterate (by omega),Int.toNat_of_nonneg pos]
  omega

theorem Shift.move_trial (s : Shift a j h q) (F : Form) (hk : j ≤ k) (z : ℤ) :
    F.trial a (k+h) (z+q) = F.trial a k z + F.slope*q := by
  have eq (i : ℕ) : a (k+h+i) = a (k+i)+q := by rw [add_right_comm,s _ (by omega)]
  simp only [Form.trial,Form.slope,eq,mul_add,add_mul,sum_add_distrib,sum_mul]
  ring

theorem high_all (s : Shift a j h q) (hs : 2 ≤ F.slope) (hh : 0 < h)
    (hq : 0 < q) (hm : j < M) (base : ∀ r < h, High F a (M+r)) :
    ∀ k ≥ M, High F a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ge
    by_cases small : k < M+h
    · simpa [Nat.add_sub_of_le ge] using base (k-M) (by omega)
    have old := ih (k-h) (by omega) (by omega)
    have top := s (k-h+F.d) (by omega)
    have bot := s (k-h+F.d-1) (by omega)
    rw [show k-h+F.d+h = k+F.d by omega] at top
    rw [show k-h+F.d-1+h = k+F.d-1 by omega] at bot
    intro x hx
    rw [mem_Ioc] at hx
    have low := old (x-q) (mem_Ioc.mpr (by omega))
    have comp := s.move_trial F (k := k-h) (by omega) (x-q)
    rw [sub_add_cancel,show k-h+h = k by omega] at comp
    linarith [mul_le_mul_of_nonneg_right hs hq.le]

/-- There is no need to know which classes a skipped integer comes from:
one class in the finite residue cover provides an actual earlier output. -/
theorem Checks.sound (c : Checks F a j h q M) (s : Shift a j h q) : F.Run a := by
  classical
  obtain ⟨hs,hh,hq,hm,init,first,inc,early,far,base,tested⟩ := c
  have bal := (test_iff hs hq).mp tested
  have mono := s.strict hh inc
  have high := high_all s hs hh hq (show j < M by omega) base
  have up (k : ℕ) (hk : M ≤ k) : a (k+F.d) < F.value a k :=
    high k hk _ (mem_Ioc.mpr ⟨mono (by omega),le_rfl⟩)
  have sh := s.outputs F
  have large (k : ℕ) (hk : M ≤ k) (i : ℕ) (hi : i < j+h) :
      F.value a i ≤ a (k+F.d-1) := (far i hi).trans (mono.monotone (by omega))
  refine ⟨init,first,mono,?_,?_⟩
  · intro k
    rcases lt_or_ge k M with lo|ge
    · exact (early _ lo).1
    have higher := up k ge
    refine ⟨?_,higher.ne',?_⟩
    · intro i _ eq
      by_cases small : i < j
      · have := large k ge i (by omega)
        have := mono (show k+F.d-1 < k+F.d by omega)
        omega
      have found := sh.residue hh (le_of_not_gt small)
      rw [eq] at found
      exact (bal _).mp (s.residue hh (by omega)) found
    exact fun i hi => (lt_trans (mono hi) higher).ne'
  intro k x hx ok
  by_contra! smaller
  rcases lt_or_ge k M with lo|ge
  · exact (early _ lo).2 _ (mem_Ioo.mpr ⟨hx,smaller⟩) ok
  rw [ite_eq_right (by omega : k+F.d ≠ 0)] at hx
  have absent : ¬ Residues a j h q x := by
    intro mem
    have bounds (i : ℕ) (hi : i < j+h) : a i ≤ x := by
      exact (mono.monotone (show i ≤ k+F.d-1 by omega)).trans hx.le
    obtain ⟨l,hl⟩ := s.hit hq mem bounds
    have := mono.lt_iff_lt.mp (show a (k+F.d-1) < a l by omega)
    have := mono.lt_iff_lt.mp (show a l < a (k+F.d) by omega)
    omega
  have hit := not_not.mp (mt (bal x).mpr absent)
  obtain ⟨i,hi⟩ := sh.hit (mul_pos (by omega) hq) hit
    (fun i hi => (large k ge i hi).trans hx.le)
  by_cases prior : i < k
  · exact ok.1 i prior hi
  have := up i (by omega)
  have := mono.monotone (show k+F.d ≤ i+F.d by omega)
  omega

end Greedy.Trap
