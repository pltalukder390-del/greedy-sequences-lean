module

public import Conjectures.Spectral.Period
public import Conjectures.Spectral.Spectrum

/-!
# Counterexamples to Conjecture 1.19, first clause

The equal pair (t,t) has a minimal three-state machine with simple
spectrum 2t, 1, -1. Yet it has logarithmically large excursions of
both signs and its terms are not 2t-regular. Even the parity of
the terms is not automatic.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spectral

variable {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ}

theorem impossible_alignment (h : (pair t ht).Run a) {σ : Type} {key : ℕ → σ}
    {pad : ℕ}
    (blocks : ∀ p q, key p = key q → ∀ k r : ℕ, r+pad < radix t^k →
      delta a (radix t^k*p+r) = delta a (radix t^k*q+r))
    {p q u v : ℕ} (hu : a (radix t*p+u) = ↑((radix t+1)*p))
    (hv : a (radix t*q+v) = ↑((radix t+1)*q))
    (keyEq : key (radix t*p) = key (radix t*q))
    (markEq : mark a ((radix t+1)*p) = mark a ((radix t+1)*q))
    (lt : u < v) : False := by
  let b := radix t
  let d := v-u
  let l := b*d+v+pad+1
  let M := b^(2*l)
  let k := 2*(l+1)
  let B := b^k
  let i := b^2*(b*q)+v
  let J := B*(b*q)+v
  let I := B*(b*p)+u
  have hb : 4 ≤ b := base_lb ht
  have mw : l < M := by
    exact lt_of_le_of_lt (by omega : l ≤ 2*l)
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) (2*l)))
  have hB : 4*M ≤ B := by
    unfold B k M
    rw [show 2*(l+1) = 2+2*l by omega,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have jp : a J = ↑(B*((b+1)*q)) := scaled_anchor h hv (l+1)
  have ip : a I = ↑(B*((b+1)*p)) := scaled_anchor h hu (l+1)
  have start : a J = (radix t:ℤ)^(2*l)*a i := by
    have hi : a i = ↑(b^2*((b+1)*q) : ℕ) := scaled_anchor h hv 1
    rw [jp,hi]
    change ↑(b^(2*(l+1))*((b+1)*q) : ℕ) = (b:ℤ)^(2*l)*↑(b^2*((b+1)*q) : ℕ)
    rw [show 2*(l+1) = 2*l+2 by omega,pow_add,mul_assoc,Nat.cast_mul,Nat.cast_pow]
  have text (z : ℕ) (hz : z < B) : Occurs a (a I+z) ↔ Occurs a (a J+z) := by
    rw [ip,jp,← Nat.cast_add,← Nat.cast_add]
    exact same_bits h markEq k z hz
  apply no_short_period h (d := d) (by unfold d; omega)
    (by change b*d < l; unfold l; omega) start
  intro r hr
  change r < M at hr
  have shifted := blocks _ _ keyEq k (v+r) (by
    change v+r+pad < B
    have : v+pad < l := by unfold l; omega
    omega)
  have prev : delta a (I+(r+d)) = delta a (J+r) := by
    rw [show I+(r+d) = B*(b*p)+(v+r) by unfold I d; omega,
      show J+r = B*(b*q)+(v+r) by unfold J; omega]
    exact shifted
  have : d < M := by unfold d l at *; omega
  have after := (same_gaps h text (r+d) (by omega)).2
  rw [← Nat.add_assoc J] at after
  exact prev.symm.trans after

theorem no_gap_blocks (h : (pair t ht).Run a) : ¬ GapBlocks (radix t) a := by
  rintro ⟨σ,fin,key,pad,blocks⟩
  let : Fintype σ := Fintype.ofFinite σ
  let : Fintype Mark := Fintype.ofFinite Mark
  choose p hp using anchor h
  let state (r : ℕ) := (key (radix t*p r), mark a ((radix t+1)*p r))
  obtain ⟨u,v,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite state
  have hk := congrArg Prod.fst he
  have hm := congrArg Prod.snd he
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact impossible_alignment h blocks (hp u) (hp v) hk hm hl
  exact impossible_alignment h blocks (hp v) (hp u) hk.symm hm.symm hl

theorem gaps_nonautomatic (h : (pair t ht).Run a) {f : ℕ → ℤ} {c : ℕ}
    (hf : ∀ n, f (n+c) = delta a n) : ¬ AutomaticOutput (radix t) f :=
  fun ha => no_gap_blocks h (gap_blocks ha.blocks hf)

theorem parity_nonautomatic (h : (pair t ht).Run a) {f : ℕ → ℤ} {c : ℕ}
    (hf : ∀ n, f (n+c) = a n) : ¬ AutomaticOutput (radix t) (fun n => f n % 2) :=
  fun ha => no_gap_blocks h (parity_blocks h ha.blocks hf)

theorem nonregular (h : (pair t ht).Run a) {f : ℕ → ℤ} {c : ℕ}
    (hf : ∀ n, f (n+c) = a n) : ¬ Regular (radix t) f :=
  fun hr => no_gap_blocks h (parity_blocks h hr.binary hf)

/-- Family of counterexamples, including the exact spectrum over any
characteristic-zero field, existence, and both indexing conventions. -/
theorem counterexample_1_19 (ht : 2 ≤ t) :
    (pair t ht).slope = radix t ∧ (∃ a, (pair t ht).Run a) ∧ Minimal t ∧
    (∀ (K : Type) [Field K] [CharZero K] (z : K),
      Eigen t z ↔ z = (radix t:K) ∨ z = 1 ∨ z = -1) ∧
    ∀ a, (pair t ht).Run a →
    (∀ ds, ds ∈ (machine t).accepts ↔ Occurs a (readDigits ds)) ∧
    (∀ M : ℤ, ∃ i j : ℕ, M*((i:ℤ)+1 + ((j:ℤ)+1)) <
      ((i:ℤ)+1)*a j - ((j:ℤ)+1)*a i) ∧
    (∀ c : ℕ, ∀ f : ℕ → ℤ, (∀ n, f (n+c) = a n) → ¬ Regular (radix t) f) ∧
    ¬ AutomaticOutput (radix t) (delta a) :=
  ⟨slope ht,⟨_,exists_run ht⟩,minimal ht,fun _ _ _ => spectrum ht,
    fun _ h => ⟨recognizes h,no_line h,fun _ _ hf => nonregular h hf,
      gaps_nonautomatic h (c := 0) (fun _ => rfl)⟩⟩

end Greedy.Spectral
