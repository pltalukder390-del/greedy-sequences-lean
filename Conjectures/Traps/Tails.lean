module

public import Conjectures.Unit.Periodic

/-!
# From gaps to a periodic subset of the integers

The tail of any sequence obeying a shift law has a finite list of
residues, even if the sequence is not monotone and has repetitions.
We will use this both for the greedy terms and for their forbidden values.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Trap

def Shift (a : ℕ → ℤ) (j h : ℕ) (q : ℤ) : Prop :=
  ∀ i ≥ j, a (i+h) = a i + q

def Residues (a : ℕ → ℤ) (j h : ℕ) (q x : ℤ) : Prop :=
  ∃ r < h, x%q = a (j+r)%q

def Pure (a : ℕ → ℤ) (h : ℕ) (q : ℤ) : Prop :=
  StrictMono a ∧ 0 < h ∧ 0 < q ∧ Shift a 0 h q

def Tail (P Q : ℤ → Prop) : Prop :=
  ∃ t : ℤ, ∀ x ≥ t, P x ↔ Q x

def Eventual (P : ℕ → Prop) : Prop :=
  ∃ t p : ℕ, 0 < p ∧ ∀ x ≥ t, P x ↔ P (x+p)

variable {a : ℕ → ℤ} {j h : ℕ} {q x y : ℤ} {F : Form}

theorem identical {t : ℕ → ℤ} (same : x%q = y%q) :
    Residues t j h q x ↔ Residues t j h q y := by
  unfold Residues
  rw [same]

theorem Shift.iterate (s : Shift a j h q) {i : ℕ} (hi : j ≤ i) (n : ℕ) :
    a (i+h*n) = a i + q*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,s _ (by omega),ih,Nat.cast_succ]
    ring

theorem Shift.tail (s : Shift a j h q) (hh : 0 < h) (hq : 0 < q) :
    Tail (Occurs a) (Residues a j h q) := by
  obtain ⟨u,hu,maxu⟩ := Finset.exists_max_image (Finset.range (j+h)) a
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨a u+1,?_⟩
  intro x hx
  constructor
  · rintro ⟨i,rfl⟩
    have hi : j ≤ i := by
      by_contra! bad
      exact (maxu i (Finset.mem_range.mpr (by omega))).not_gt (by omega)
    let r := (i-j)%h
    let n := (i-j)/h
    have hr : r < h := Nat.mod_lt _ hh
    have eq : a i = a (j+r)+q*n := by
      have p : r+h*n = i-j := Nat.mod_add_div _ _
      exact (congrArg a (show i = j+r+h*n by omega)).trans (s.iterate (by omega) n)
    exact ⟨r,hr,by rw [eq,Int.add_mul_emod_self_left]⟩
  rintro ⟨r,hr,he⟩
  have hb := maxu (j+r) (Finset.mem_range.mpr (by omega))
  have zero := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he
  have mul := Int.emod_add_mul_ediv (x-a (j+r)) q
  have pos := Int.ediv_nonneg (show 0 ≤ x-a (j+r) by omega) hq.le
  refine ⟨j+r+h*((x-a (j+r))/q).toNat,?_⟩
  rw [s.iterate (by omega),Int.toNat_of_nonneg pos]
  omega

theorem shift_of_gaps (inc : StrictMono a) (per : PeriodicGaps a) :
    ∃ j h q, 0 < h ∧ 0 < q ∧ Shift a j h q := by
  obtain ⟨j,h,hh,eq⟩ := per
  refine ⟨j,h,a (j+h)-a j,hh,sub_pos.mpr (inc (by omega)),?_⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => omega
  | succ i hi ih =>
    have := eq i hi
    rw [show i+1+h = i+h+1 by omega]
    omega

theorem gaps_of_shift (hh : 0 < h) (s : Shift a j h q) : PeriodicGaps a := by
  refine ⟨j,h,hh,fun i hi => ?_⟩
  rw [show i+h+1 = i+1+h by omega,s _ (by omega),s _ hi]
  omega

theorem periodic_of_match (hq : 0 < q) {t : ℕ → ℤ}
    (tail : Tail (Occurs a) (Residues t j h q)) :
    Eventual (fun n => Occurs a n) := by
  obtain ⟨u,rep⟩ := tail
  refine ⟨u.toNat,q.toNat,by omega,fun n hn => ?_⟩
  change Occurs a (n:ℤ) ↔ Occurs a ↑(n+q.toNat)
  rw [rep _ (by omega),rep _ (by omega)]
  apply identical
  rw [Nat.cast_add,Int.toNat_of_nonneg hq.le,Int.add_emod_right]

theorem shift_of_period (run : F.Run a) (per : Eventual (fun n => Occurs a n)) :
    ∃ j h q, 0 < h ∧ 0 < q ∧ Shift a j h q := by
  obtain ⟨t,p,hp,eq⟩ := per
  have step (z : ℤ) (hz : t ≤ z) : Occurs a z ↔ Occurs a (z+p) := by
    have e := eq z.toNat (by omega)
    dsimp only at e
    rwa [Nat.cast_add,Int.toNat_of_nonneg (by omega)] at e
  have high (i : ℕ) (hi : t ≤ i) : t ≤ a i := by have := run.growth i; omega
  obtain ⟨m,hm⟩ := (step _ (high t le_rfl)).mp ⟨t,rfl⟩
  have lt : t < m := run.inc.lt_iff_lt.mp (by omega)
  let h := m-t
  refine ⟨t,h,p,by unfold h; omega,by omega,?_⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => rwa [show t+h = m by unfold h; omega]
  | succ i hi ih =>
    obtain ⟨l,hl⟩ := (step _ (high (i+1) (by omega))).mp ⟨_,rfl⟩
    have rise := run.inc (show i < i+1 by omega)
    have lgt : i+h < l := run.inc.lt_iff_lt.mp (by omega)
    have le := run.inc.monotone (show i+1+h ≤ l by omega)
    have gt := run.inc (show i+h < i+1+h by omega)
    have hi' := high i hi
    obtain ⟨v,hv⟩ := (step (a (i+1+h)-p) (by omega)).mpr
      ⟨i+1+h,by omega⟩
    have vgt : i < v := run.inc.lt_iff_lt.mp (by omega)
    have back := run.inc.monotone (show i+1 ≤ v by omega)
    omega

theorem periodic_iff_gaps (run : F.Run a) :
    Eventual (fun n => Occurs a n) ↔ PeriodicGaps a := by
  constructor
  · intro per
    obtain ⟨_,_,_,hh,_,s⟩ := shift_of_period run per
    exact gaps_of_shift hh s
  intro per
  obtain ⟨_,_,_,hh,hq,s⟩ := shift_of_gaps run.inc per
  exact periodic_of_match hq (s.tail hh hq)

end Greedy.Trap
