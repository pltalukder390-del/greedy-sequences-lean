module

public import FollowUp.RateHarmonic

/-!
# Total cost of the common priority rule

Each site above M/K pays for M/x possible lengths, rounded down.
The dyadic harmonic estimate controls the sum of these losses.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def options (b : Box) (W M x : ℕ) : Finset Label := joint b W x (M/x)

def wanted (b : Box) (W M L : ℕ) (U : ℕ → Finset ℕ) (x : ℕ) : Finset Label :=
  prefer b W x L (M/x) (U x)

def kept (b : Box) (W K M L : ℕ) (U : ℕ → Finset ℕ) (win : ℕ → Label) : Finset ℕ :=
  (arena K M).filter (fun x => win x ∈ wanted b W M L U x)

theorem mem_kept {b : Box} {W K M L x : ℕ} {U : ℕ → Finset ℕ} {win : ℕ → Label} :
    x ∈ kept b W K M L U win ↔ x ∈ arena K M ∧ win x ∈ wanted b W M L U x :=
  mem_filter

def credit (b : Box) (M L : ℕ) (U : ℕ → Finset ℕ) (x : ℕ) : ℕ :=
  L*b.raw (U x) - 5*(M/x)*b.mass

theorem credit_sum (b : Box) (K M L : ℕ) (U : ℕ → Finset ℕ) :
    L*(∑ x ∈ arena K M, b.raw (U x)) ≤
      (∑ x ∈ arena K M, credit b M L U x) + 5*(∑ x ∈ arena K M, M/x)*b.mass := by
  rw [mul_sum,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [credit]
  omega

theorem Smooth.winners {b : Box} {n K M W : ℕ} (s : Smooth b K (n*K))
    (hn : 1 ≤ n) (hk : K = 2^n) (pw : 0 < W)
    (big : K*(b.G*b.G*W) ≤ M) (U : ℕ → Finset ℕ) :
    ∃ win, Coherent (arena K M) (options b W M) win ∧
      K*(∑ x ∈ arena K M, b.raw (U x)) ≤
        K*b.mass*(kept b W K M (n*K) U win).card + 10*M*b.mass := by
  have pl : 0 < n*K := Nat.mul_pos hn (hk.symm ▸ (Nat.pow_pos (by decide : 0 < 2)))
  have avail (x : ℕ) (hx : x ∈ arena K M) : (options b W M x).Nonempty :=
    card_pos.mp (lt_of_lt_of_le s.pos (mass_le_joint b (height_range hx).1 (s.injective pw big hx)))
  have sub (x : ℕ) (hx : x ∈ arena K M) : wanted b W M (n*K) U x ⊆ options b W M x :=
    s.prefer_joint pl (height_range hx).1 (height_range hx).2 W x _
  have score (x : ℕ) (hx : x ∈ arena K M) :
      credit b M (n*K) U x * (options b W M x).card ≤
        n*K*b.mass*(wanted b W M (n*K) U x).card :=
    s.local_score pl (height_range hx).1 (height_range hx).2 (s.injective pw big hx) _
  obtain ⟨win,hco,paid⟩ := common_choice avail sub score
  rw [award_card] at paid
  refine ⟨win,hco,?_⟩
  have gain := credit_sum b K M (n*K) U
  have error :
      5*(∑ x ∈ arena K M, M/x)*b.mass ≤ n*(10*M*b.mass) := by
    have hlim := le_trans (height_sum hk M)
      (Nat.mul_le_mul_right M (show n+1 ≤ 2*n by omega))
    calc
      _ ≤ 5*(2*n*M)*b.mass := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlim)
      _ = _ := by ring
  apply (Nat.mul_le_mul_left_iff hn).mp
  rw [Nat.mul_add n,← Nat.mul_assoc n K,← Nat.mul_assoc n (K*b.mass),
    ← Nat.mul_assoc n K]
  exact gain.trans (Nat.add_le_add paid error)

end Greedy.Rates
