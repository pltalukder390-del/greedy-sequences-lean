module

public import Conjectures.Traps.Tails

/-!
# The exact residue test for a periodic trap (Thanh, Conjecture 1.22)

A period with h terms has span q. All its translates occupy the indicated
classes mod q. Their forbidden values occupy classes mod S*q. In one
common period, the two supports must be complementary sets; the forbidden
values need not be distinct.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Trap

def Balance (F : Form) (a : ℕ → ℤ) (j h : ℕ) (q : ℤ) : Prop :=
  ∀ x : ℤ, Residues a j h q x ↔ ¬ Residues (F.value a) j h (F.slope*q) x

/-- Both the selected classes and the covering rule are tested on one
common period. This definition uses only h+d consecutive terms. -/
def test (F : Form) (a : ℕ → ℤ) (j h : ℕ) (q : ℤ) : Bool :=
  decide (∀ n < (F.slope*q).toNat,
    (∃ r < h, (n:ℤ)%q = a (j+r)%q) ↔
    ¬ ∃ r < h, (n:ℤ)%(F.slope*q) = F.value a (j+r)%(F.slope*q))

/-- A periodic set, given by an increasing list of representatives repeated
by translation. All translates, including negative ones, participate. -/
def Full (F : Form) (a : ℕ → ℤ) (h : ℕ) (q : ℤ) : Prop :=
  Pure a h q ∧ Balance F a 0 h q

variable {a : ℕ → ℤ} {j h : ℕ} {q : ℤ} {F : Form}

theorem Shift.outputs (s : Shift a j h q) (F : Form) :
    Shift (F.value a) j h (F.slope*q) := by
  intro i hi
  apply Form.translate_value
  intro u _
  rw [show i+h+u = i+u+h by omega,s _ (by omega)]

theorem test_iff (hs : 2 ≤ F.slope) (hq : 0 < q) :
    test F a j h q = true ↔ Balance F a j h q := by
  rw [test,decide_eq_true_eq]
  have pos : 0 < F.slope*q := mul_pos (by omega) hq
  constructor
  · intro v x
    let n := (x%(F.slope*q)).toNat
    have hn : n < (F.slope*q).toNat := by
      have := Int.emod_lt_of_pos x pos
      unfold n; omega
    have he : (n:ℤ) = x%(F.slope*q) := Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
    have ha : x%q = (n:ℤ)%q := by
      rw [he,Int.emod_emod_of_dvd _ (dvd_mul_left _ _)]
    have hf : x%(F.slope*q) = (n:ℤ)%(F.slope*q) := by rw [he,Int.emod_emod]
    rw [identical ha,identical hf]
    exact v n hn
  exact fun bal n _ => bal n

theorem balance_of_shift (run : F.Run a) (hs : 2 ≤ F.slope)
    (hh : 0 < h) (hq : 0 < q) (s : Shift a j h q) :
    Balance F a j h q := by
  obtain ⟨u,hu⟩ := s.tail hh hq
  have pos : 0 < F.slope*q := mul_pos (by omega) hq
  obtain ⟨v,hv⟩ := (s.outputs F).tail hh pos
  obtain ⟨hg,gaps⟩ := Form.effective_gaps run hs
  let cutoff := (F.cost+2)*((F.d:ℤ)*F.gapBound)+F.d
  intro x
  let m := max (max u v) (cutoff+1)
  let l := max 0 (m-x)
  let y := x+(F.slope*q)*l
  have high : m ≤ y := by
    have hl : 0 ≤ l := le_max_left .. 
    have big := mul_le_mul_of_nonneg_right (show 1 ≤ F.slope*q by omega) hl
    have upper : m-x ≤ l := le_max_right ..
    unfold y; linarith
  have ha : x%q = y%q := by
    unfold y
    rw [show F.slope*q*l = q*(F.slope*l) by ring,Int.add_mul_emod_self_left]
  have hf : x%(F.slope*q) = y%(F.slope*q) := (Int.add_mul_emod_self_left ..).symm
  rw [identical ha,identical hf,← hu y (by unfold m at high; omega),
    ← hv y (by unfold m at high; omega)]
  have good : cutoff < y := by unfold m at high; omega
  have eq := Form.hole_iff run hs hg gaps good
  exact (not_iff_comm.mp eq).symm

theorem Shift.pure (s : Shift a j h q) (inc : StrictMono a) (hh : 0 < h) (hq : 0 < q) :
    Pure (fun i => a (j+i)) h q := by
  refine ⟨fun _ _ hi => inc (by omega),hh,hq,fun i _ => ?_⟩
  dsimp only
  rw [← Nat.add_assoc,s _ (by omega)]

theorem tail_value (F : Form) (a : ℕ → ℤ) (j i : ℕ) :
    F.value (fun k => a (j+k)) i = F.value a (j+i) := by
  simp only [Form.value,Form.trial,Nat.add_assoc]

theorem conjecture_1_22 (run : F.Run a) (hs : 2 ≤ F.slope) :
    PeriodicGaps a ↔
      ∃ (t : ℕ → ℤ) (h : ℕ) (q : ℤ), Full F t h q ∧ Tail (Occurs a) (Residues t 0 h q) := by
  constructor
  · intro per
    obtain ⟨j,h,q,hh,hq,s⟩ := shift_of_gaps run.inc per
    refine ⟨fun i => a (j+i),h,q,⟨s.pure run.inc hh hq,?_⟩,?_⟩
    · intro x
      simpa only [Residues,zero_add,tail_value] using balance_of_shift run hs hh hq s x
    simpa only [Tail,Residues,zero_add] using s.tail hh hq
  rintro ⟨t,h,q,⟨pure,_⟩,tail⟩
  exact (periodic_iff_gaps run).mp (periodic_of_match pure.2.2.1 tail)

/-- Checking the residue conditions for any proposed period is finite. -/
theorem test_of_shift (run : F.Run a) (hs : 2 ≤ F.slope)
    (hh : 0 < h) (hq : 0 < q) (s : Shift a j h q) : test F a j h q = true :=
  (test_iff hs hq).mpr (balance_of_shift run hs hh hq s)

end Greedy.Trap
