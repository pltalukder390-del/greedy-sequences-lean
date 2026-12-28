module

public import Conjectures.Positive.Model

/-!
# An eventual shift law propagates to the very first term

Above the start of a periodic tail the ordered forbidden values are exactly
the complementary sequence. Compare the predecessors of two known holes,
then use the nonzero first coefficient to recover the previous input.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Positive
open Trap

variable {F : Form} {a : ℕ → ℤ} {j h : ℕ} {q : ℤ}

theorem membership (inc : StrictMono a) (s : Shift a j h q)
    {z : ℤ} (hz : a j ≤ z) : Occurs a z ↔ Occurs a (z+q) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i+h,s i (inc.le_iff_le.mp hz)⟩
  rintro ⟨i,hi⟩
  have ge : j+h ≤ i := inc.le_iff_le.mp (by rw [s _ le_rfl]; omega)
  have eq := s (i-h) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at eq
  exact ⟨i-h,by omega⟩

theorem multiple (inc : StrictMono a) (s : Shift a j h q) (hq : 0 < q)
    {z : ℤ} (hz : a j ≤ z) (n : ℕ) : Occurs a z ↔ Occurs a (z+n*q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : a j ≤ z+n*q := hz.trans (le_add_of_nonneg_right (by positivity))
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← membership inc s hi]
    exact ih

theorem shifted_holes (p : Positive F) (run : F.Run a) (s : Shift a j h q)
    (hq : 0 < q) {z : ℤ} (hz : a j ≤ z) :
    Occurs (F.value a) z ↔ Occurs (F.value a) (z+F.slope*q) := by
  have hs := p.large
  have pos := (run.pos j).trans_le hz
  rw [← p.holes run pos,← p.holes run (show 0 < z+F.slope*q by positivity)]
  simpa only [Int.toNat_of_nonneg (show 0 ≤ F.slope by omega)] using
    not_congr (multiple run.inc s hq hz F.slope.toNat)

private theorem predecessors (p : Positive F) (run : F.Run a)
    (s : Shift a (j+1) h q) (hq : 0 < q) :
    F.value a (j+h) = F.value a j + F.slope*q := by
  have next := s.outputs F (j+1) le_rfl
  rw [show j+1+h = j+h+1 by omega] at next
  have high := p.forward run j
  have inc := p.ordered run
  obtain ⟨m,hm⟩ := (p.shifted_holes run s hq high.le).mp ⟨j,rfl⟩
  have low : F.value a j < F.value a (j+1) := inc (by omega)
  have below : m < j+h+1 := inc.lt_iff_lt.mp (by omega)
  have cmp := inc.monotone (show m ≤ j+h by omega)
  by_contra wrong
  let z := F.value a (j+h)-F.slope*q
  have hz : F.value a j < z := by unfold z; omega
  have ne := inc (show j+h < j+h+1 by omega)
  have hz' : z < F.value a (j+1) := by unfold z; omega
  obtain ⟨l,hl⟩ := (p.shifted_holes run s hq (high.trans hz).le).mpr ⟨j+h,by unfold z; omega⟩
  have := inc.lt_iff_lt.mp (show F.value a j < F.value a l by omega)
  have := inc.lt_iff_lt.mp (show F.value a l < F.value a (j+1) by omega)
  omega

private theorem previous (p : Positive F) (run : F.Run a)
    (s : Shift a (j+1) h q) (hq : 0 < q) : a (j+h) = a j + q := by
  have tail (u : ℕ) (hu : 0 < u) : a (j+h+u) = a (j+u)+q := by
    rw [show j+h+u = j+u+h by omega,s _ (by omega)]
  have sums : (∑ i ∈ others F, F.c i * a (j+h+i)) =
      (∑ i ∈ others F, F.c i*a (j+i)) + (∑ i ∈ others F, F.c i)*q := by
    rw [sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [tail _ (member hi).1,mul_add]
  have he := p.predecessors run s hq
  unfold Form.value at he
  rw [p.split,p.split,sums,tail _ p.wide,p.split_slope,mass] at he
  apply mul_left_cancel₀ p.first.ne'
  linarith

theorem pure_shift (p : Positive F) (run : F.Run a)
    (s : Shift a j h q) (hq : 0 < q) : Shift a 0 h q := by
  induction j with
  | zero => exact s
  | succ j ih =>
    apply ih
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | gt
    · exact p.previous run s hq
    exact s i gt

/-- The entire ordered hole sequence has a shorter shift with the *same*
span as the input sequence. -/
theorem shorter (p : Positive F) (run : F.Run a)
    (s : Shift a 0 h q) (hq : 0 < q) :
    ∃ t, 0 < t ∧ t < h ∧ Shift (F.value a) 0 t q := by
  have pos : 0 < F.value a 0 := (run.pos _).trans (p.output_gt run 0)
  have eq (x : ℤ) (hx : 0 < x) : Occurs (F.value a) x ↔ Occurs (F.value a) (x+q) := by
    rw [← p.holes run hx,← p.holes run (by omega : 0 < x+q)]
    exact not_congr (membership run.inc s (by rw [p.first_term run]; omega))
  obtain ⟨t,ht⟩ := (eq _ pos).mp ⟨0,rfl⟩
  have inc := p.ordered run
  have lt : 0 < t := inc.lt_iff_lt.mp (by omega)
  have smaller : t < h := by
    have hs := p.large
    have old := s.outputs F 0 le_rfl
    rw [zero_add] at old
    apply inc.lt_iff_lt.mp
    linarith [mul_le_mul_of_nonneg_right hs hq.le]
  refine ⟨t,lt,smaller,?_⟩
  intro i _
  induction i with
  | zero => simpa using ht
  | succ i ih =>
    have ip := pos.trans_le (inc.monotone (Nat.zero_le i))
    have rise := inc (show i < i+1 by omega)
    obtain ⟨m,hm⟩ := (eq _ (ip.trans rise)).mp ⟨i+1,rfl⟩
    have mgt : i+t < m := inc.lt_iff_lt.mp (by omega)
    have high := inc.monotone (show i+1+t ≤ m by omega)
    have low := inc (show i+t < i+1+t by omega)
    obtain ⟨l,hl⟩ := (eq (F.value a (i+1+t)-q) (by omega)).mpr ⟨i+1+t,by omega⟩
    have lgt : i < l := inc.lt_iff_lt.mp (by omega)
    have back := inc.monotone (show i+1 ≤ l by omega)
    omega

end Greedy.Positive
