module

public import Conjectures.Nonpositive.Density

/-!
# A finite certificate of survival and periodicity at zero sum

The certificate checks a finite path through two equal normalized
windows. Every step in between must be quiet. The second occurrence
then starts another traversal, even before survival has been established.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Form

variable {F : Form} {a : ℕ → ℤ} {n m : ℕ}

def Checked (F : Form) (a : ℕ → ℤ) (k : ℕ) : Prop :=
  F.Legal a k (a (k+F.d)) ∧ F.Quiet a k

theorem Checked.old_next (h : F.Path a) (hd : 0 < F.d) (hn : F.Checked a n) :
    ∀ j < n+1, F.value a j ≤ a (n+1+F.d-1) := by
  intro j hj
  have hle : F.value a j ≤ a (n+F.d-1) := by
    by_cases early : j < n
    · exact hn.2.1 j early
    rw [show j = n by omega]
    exact hn.2.2 _ (h.inc (by omega)) le_rfl
  exact hle.trans (h.inc.monotone (by omega))

theorem Checked.forward (h : F.Path a) (hs : F.slope = 0)
    (lt : n < m) (same : Matches a (F.d-1) n m) (ok : F.Checked a n)
    (old : ∀ j < m, F.value a j ≤ a (m+F.d-1)) :
    F.Checked a m ∧ Matches a F.d n m := by
  have hd := zero_len hs
  let δ := a m-a n
  have pos : 0 < δ := sub_pos.mpr (h.inc lt)
  have low : a (m+F.d-1) = a (n+F.d-1)+δ := by
    rw [show m+F.d-1 = m+(F.d-1) by omega,show n+F.d-1 = n+(F.d-1) by omega]
    exact same _ le_rfl
  have hi : a (n+F.d-1) < a (n+F.d) := h.inc (by omega)
  have value_low := ok.2.2 _ hi le_rfl
  have yes : F.Legal a m (a (n+F.d)+δ) := by
    refine ⟨fun j hj => (old j hj).trans_lt (by omega) |>.ne,?_,?_⟩
    · rw [shift_zero hs same]
      omega
    intro j _
    rw [shift_zero hs same]
    by_cases hj : j < n+F.d
    · exact ok.1.2.2 _ hj
    have := h.inc.monotone (show n+F.d ≤ j by omega)
    omega
  have lo : previous a (m+F.d) < a (n+F.d)+δ := by
    rw [previous,ite_eq_right (by omega : m+F.d ≠ 0)]
    omega
  have up := h.least m _ lo yes
  have legal := h.ready m _ lo yes
  have step : a (m+F.d-1) < a (m+F.d) := h.inc (by omega)
  have shift (x : ℤ) : F.trial a n (x-δ) = F.trial a m x := by
    simpa only [δ,sub_add_cancel] using (shift_zero hs same (x-δ)).symm
  have quiet : F.Quiet a m := by
    refine ⟨old,fun x hx hx' => ?_⟩
    rw [← shift]
    have := ok.2.2 (x-δ) (by omega) (by omega)
    omega
  have back : F.Legal a n (a (m+F.d)-δ) := by
    refine ⟨fun j hj => (ok.2.1 j hj).trans_lt (by omega) |>.ne,?_,?_⟩
    · have := ok.2.2 (a (m+F.d)-δ) (by omega) (by omega)
      omega
    intro j hj
    rw [shift]
    exact legal.2.2 j (by omega)
  have le := h.least n _ (show previous a (n+F.d) < a (m+F.d)-δ by
    rw [previous,ite_eq_right (by omega : n+F.d ≠ 0)]
    omega) back
  refine ⟨⟨legal,quiet⟩,fun i hi => ?_⟩
  by_cases he : i < F.d
  · exact same i (by omega)
  rw [show i = F.d by omega]
  unfold δ at *
  omega

def Cert (F : Form) (a : ℕ → ℤ) (n m : ℕ) : Prop :=
  n < m ∧ (∀ i < m, F.Legal a i (a (i+F.d))) ∧
    (∀ i < m, n ≤ i → F.Quiet a i) ∧ Matches a (F.d-1) n m

theorem Cert.repeat (h : F.Path a) (hs : F.slope = 0) (cert : F.Cert a n m) (r : ℕ) :
    F.Checked a (m+r) ∧ Matches a F.d (n+r) (m+r) := by
  obtain ⟨lt,legal,quiet,start⟩ := cert
  have hd := zero_len hs
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have valid (i : ℕ) (lo : n ≤ i) (hi : i < m+r) : F.Checked a i := by
      by_cases he : i < m
      · exact ⟨legal i he,quiet i he lo⟩
      have eq := (ih (i-m) (by omega)).1
      rwa [Nat.add_sub_of_le (by omega : m ≤ i)] at eq
    have local_eq : Matches a (F.d-1) (n+r) (m+r) := by
      cases r with
      | zero => exact start
      | succ u =>
        have match' := (ih u (by omega)).2
        intro i hi
        have h1 := match' 1 hd
        have hi' := match' (1+i) (by omega)
        rw [← Nat.add_assoc,← Nat.add_assoc] at hi'
        rw [show m+u.succ = m+u+1 by omega,show n+u.succ = n+u+1 by omega]
        omega
    have prev := Checked.old_next h hd (valid (m+r-1) (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m+r)] at prev
    exact Checked.forward h hs (by omega) local_eq (valid _ (by omega) (by omega)) prev

theorem Cert.sound (h : F.Path a) (hs : F.slope = 0) (cert : F.Cert a n m) :
    F.Run a ∧ ∀ i ≥ n, a (i+(m-n)+1)-a (i+(m-n)) = a (i+1)-a i := by
  have lt := cert.1
  refine ⟨⟨h.init,h.first,h.inc,?_,h.least⟩,?_⟩
  · intro k
    by_cases he : k < m
    · exact cert.2.1 k he
    have ready := (cert.repeat h hs (k-m)).1.1
    rwa [Nat.add_sub_of_le (by omega : m ≤ k)] at ready
  intro i hi
  have he := (cert.repeat h hs (i-n)).2 1 (zero_len hs)
  rw [show m+(i-n) = i+(m-n) by omega,Nat.add_sub_of_le hi] at he
  omega

theorem Cert.complete (h : F.Run a) (hs : F.slope = 0) (per : PeriodicGaps a) :
    ∃ n m, F.Cert a n m := by
  have hc := F.cost_nonneg
  have rel := relative_from_density h ((density_iff_periodic_zero h hs).mpr per)
    (F.cost*F.d) (by positivity)
  obtain ⟨T,quiet⟩ := quiet_of_relative h hs rel
  obtain ⟨N,p,hp,eq⟩ := per
  let n := T+N
  refine ⟨n,n+p,by omega,fun i _ => h.accepts i,fun i _ hi => quiet i (by unfold n at hi; omega),
    fun i _ => ?_⟩
  have move (r : ℕ) : a (n+p+r) = a (n+r)+(a (n+p)-a n) := by
    induction r with
    | zero => simp
    | succ j ih =>
      have he := eq (n+j) (by unfold n; omega)
      rw [show n+j+p = n+p+j by omega] at he
      rw [← Nat.add_assoc (n+p),← Nat.add_assoc n j]
      omega
  exact move i

end Greedy.Form
