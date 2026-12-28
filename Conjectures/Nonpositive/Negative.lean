module

public import Conjectures.Nonpositive.Active

/-!
# Strictly negative sums: all late trial outputs are negative

Once a relatively short window occurs at sufficient height, all trials in
a short interval have negative value. Only old outputs can obstruct them.
The same computable cutoff as for positive slopes therefore works.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Form

variable {F : Form} {a : ℕ → ℤ} {i k : ℕ}

theorem Path.low (h : F.Path a) (hs : F.slope < 0)
    (hk : k+F.d = i+1) {L : ℤ} (scale : (F.cost+1)*(F.d*L) < a k)
    (recent : ∀ j, k ≤ j → j < i → a (j+1)-a j ≤ L)
    {x : ℤ} (lo : a i < x) (hi : x ≤ a i+L) :
    F.trial a k x < 0 := by
  have xp := (h.pos i).trans lo
  by_cases hd : F.d = 0
  · simp only [slope,hd,Finset.range_zero,Finset.sum_empty,zero_add] at hs
    simp only [trial,hd,Finset.range_zero,Finset.sum_empty,zero_add]
    exact mul_neg_of_neg_of_pos hs xp
  have hv : a k ≤ x := (h.inc.monotone (show k ≤ i by omega)).trans lo.le
  have prev : ∀ j < F.d, a (k+j) ≤ x :=
    fun j hj => (h.inc.monotone (show k+j ≤ i by omega)).trans lo.le
  have hd' : 1 ≤ F.d := by omega
  have hr := rise (p := a) (x := k) (B := L) (F.d-1)
    (fun j hj hj' => recent j hj (by omega))
  rw [show k+(F.d-1) = i by omega,Nat.cast_sub hd',Nat.cast_one] at hr
  have hb : x-a k ≤ (F.d:ℤ)*L := by linarith
  have hx := (abs_le.mp (trial_error (F := F) h.inc k x hv prev)).2
  have he := mul_le_mul_of_nonneg_left hb F.cost_nonneg
  have hn := mul_le_mul_of_nonneg_right (show F.slope ≤ -1 by omega) (h.pos k).le
  linarith

theorem Path.negative_tail (h : F.Path a) (hs : F.slope < 0) :
    ∀ k, 2*F.startIndex < k+F.d →
      F.Legal a k (a (k+F.d)) ∧ F.value a k < 0 ∧
        ∀ x, a (k+F.d-1) < x → x ≤ a (k+F.d) → F.trial a k x < 0 := by
  let K := (F.cost+1) * (F.d:ℤ) + 1
  let N := F.startIndex
  let W := F.cost * F.d + 2
  have hc := F.cost_nonneg
  have hd := Int.natCast_nonneg F.d
  have hw : 0 < W := by unfold W; positivity
  have hk : 1 ≤ K := by
    have := mul_nonneg (show 0 ≤ F.cost+1 by omega) hd
    unfold K
    omega
  have hk' : 0 < K := by omega
  obtain ⟨n,hn,hend,calm⟩ := h.calm K hk N (by dsimp only [N,startIndex,K]; omega)
  let L := a n/K
  have hlarge : W ≤ L := by
    have hi : K * (F.cutoff (4*K)+1) ≤ (N:ℤ) := by dsimp only [N,startIndex,K]; omega
    have hw' := mul_le_mul_of_nonneg_left (F.width_le_cutoff (by omega : 0 ≤ 4*K)) hk'.le
    have := h.growth n
    exact (Int.le_ediv_iff_mul_le hk').mpr (by rw [mul_comm]; unfold W; omega)
  have hinit : a (n+F.d)-a n ≤ L :=
    (Int.le_ediv_iff_mul_le hk').mpr (by rw [mul_comm]; exact calm)
  have hl : (F.cost+1)*(F.d*L) < a n := by
    have hc' : K*L ≤ a n := by
      rw [mul_comm]
      exact (Int.le_ediv_iff_mul_le hk').mp le_rfl
    unfold K at hc'
    linarith
  have go (j : ℕ) (hjn : n ≤ j) :
      a (j+1)-a j ≤ L ∧ (n+F.d ≤ j → F.Legal a (j+1-F.d) (a (j+1)) ∧
        ∀ x, a j < x → x ≤ a (j+1) → F.trial a (j+1-F.d) x < 0) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases early : j < n+F.d
      · have := h.inc.monotone (show j+1 ≤ n+F.d by omega)
        have := h.inc.monotone hjn
        exact ⟨by omega,by intro h'; omega⟩
      let u := j+1-F.d
      have hu : u+F.d = j+1 := by unfold u; omega
      have hk' : n ≤ u := by omega
      have low (x : ℤ) (hx : a j < x) (hx' : x ≤ a j+L) : F.trial a u x < 0 :=
        h.low hs hu (hl.trans_le (h.inc.monotone hk'))
          (fun l hl₁ hl₂ => (ih l hl₂ (by omega)).1) hx hx'
      obtain ⟨x,hx,hx',old⟩ := h.nonpos_free hs.le hu
      have v := low x hx (by unfold W at hlarge; omega)
      have ok : F.Legal a u x :=
        ⟨old,(v.trans ((h.pos _).trans hx)).ne,fun l _ => (v.trans (h.pos _)).ne⟩
      have prev : previous a (u+F.d) < x := by simpa [previous,hu] using hx
      have small := h.least u x prev ok
      have ready := h.ready u x prev ok
      rw [hu] at small ready
      unfold W at hlarge
      exact ⟨by omega,fun _ => ⟨ready,fun z h₁ h₂ => low _ h₁ (by omega)⟩⟩
  intro k late
  change 2*N < k+F.d at late
  obtain ⟨_,hnext⟩ := go (k+F.d-1) (by omega)
  obtain ⟨hlegal,hlow⟩ := hnext (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k+F.d),Nat.add_sub_cancel] at hlegal hlow
  exact ⟨hlegal,hlow _ (h.inc (by omega)) le_rfl,hlow⟩

end Greedy.Form
