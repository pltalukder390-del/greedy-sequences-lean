module

public import FollowUp.RateEnergy
public import FollowUp.RateWeights

/-!
# The mass near each wall of the divisor box
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def weight (K L Q g : ℕ) := tickets L Q (energy K Q g)

def lowerWall (n Q p : ℕ) := (divBox Q).filter fun g => g.factorization p < n

def upperWall (n Q p : ℕ) :=
  (divBox Q).filter fun g => 2*Q.factorization p < g.factorization p + n

theorem reflect_wall {Q : ℕ} (hq : 0 < Q) (n K L p : ℕ) :
    (∑ g ∈ upperWall n Q p, weight K L Q g) ≤
      ∑ g ∈ lowerWall n Q p, weight K L Q g := by
  let f := fun g => Q^2/g
  have inv : ∀ g ∈ upperWall n Q p, f (f g) = g := by
    intro g hg
    exact Nat.div_div_self ((mem_divBox hq).mp (mem_filter.mp hg).1) (Nat.pow_pos hq).ne'
  have inj : Set.InjOn f ↑(upperWall n Q p) := by
    intro x hx y hy e
    rw [← inv x hx, ← inv y hy, e]
  have sub : (upperWall n Q p).image f ⊆ lowerWall n Q p := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    obtain ⟨hg,d⟩ := mem_filter.mp hg
    have v := (mem_divBox hq).mp hg
    refine mem_filter.mpr ⟨(mem_divBox hq).mpr (Nat.div_dvd_of_dvd v), ?_⟩
    dsimp [f]
    rw [Nat.factorization_div v, Nat.factorization_pow, Finsupp.tsub_apply, smul_apply, smul_eq_mul]
    have u := Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd
      (divBox_bounds hg).1.ne' (Nat.pow_pos hq).ne').mpr v) p
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at u
    omega
  apply le_trans _ (sum_le_sum_of_subset sub)
  rw [sum_image inj]
  apply sum_le_sum
  intro g hg
  unfold weight
  dsimp [f]
  rw [reflect_energy hq (mem_filter.mp hg).1 K]

theorem lower_mass {n K Q p : ℕ} (hn : 1 ≤ n) (hp : p ∈ smallPrimes K)
    (eq : Q = centre n K) :
    2^(7*n) * (∑ g ∈ lowerWall n Q p, weight K (n*K) Q g) ≤
      ∑ g ∈ divBox Q, weight K (n*K) Q g := by
  have hq : 0 < Q := eq.symm ▸ centre_pos n K
  have pp := (mem_smallPrimes.mp hp).1.pos
  have pl := Nat.mul_pos hn (pp.trans_le (mem_smallPrimes.mp hp).2)
  have buf := centre_buffer hn hp
  rw [← eq] at buf
  let t := Q.factorization p - n
  let f := fun g => g*p^t
  have step : ∀ g ∈ lowerWall n Q p, f g ∈ divBox Q ∧
        energy K Q g = energy K Q (f g) + p*t := by
    intro g hg
    obtain ⟨hg,h⟩ := mem_filter.mp hg
    apply shift_energy hp hq hg
    dsimp [t]
    omega
  have inj : Set.InjOn f ↑(lowerWall n Q p) := by
    intro x _ y _ e
    exact Nat.mul_right_cancel (Nat.pow_pos pp) e
  have sub : (lowerWall n Q p).image f ⊆ divBox Q := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    exact (step g hg).1
  apply le_trans _ (sum_le_sum_of_subset sub)
  rw [sum_image inj, Finset.mul_sum]
  apply sum_le_sum
  intro g hg
  have d := energy_le hq (mem_filter.mp hg).1 K
  unfold weight
  rw [(step g hg).2] at d ⊢
  exact tickets_block pl d buf.2

theorem walls_cover (n K Q : ℕ) (w : ℕ → ℕ) :
    (∑ g ∈ divBox Q \ innerBox n K Q, w g) ≤
      ∑ p ∈ smallPrimes K, ((∑ g ∈ lowerWall n Q p, w g) + ∑ g ∈ upperWall n Q p, w g) := by
  simp only [lowerWall, upperWall, sum_filter, ← sum_add_distrib]
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset (show divBox Q \ innerBox n K Q ⊆ divBox Q from sdiff_subset))
  apply sum_le_sum
  intro g hg
  obtain ⟨mg,ng⟩ := mem_sdiff.mp hg
  have fail : ¬ ∀ p ∈ smallPrimes K,
      n ≤ g.factorization p ∧ g.factorization p + n ≤ 2*Q.factorization p :=
    fun h => ng (mem_innerBox.mpr ⟨mg,h⟩)
  obtain ⟨p,h⟩ := not_forall.mp fail
  obtain ⟨hp,h⟩ := not_forall.mp h
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hp)
  split_ifs <;> omega

theorem walls_total {n K Q : ℕ} (hn : 1 ≤ n) (eq : Q = centre n K) :
    2^(7*n) * (∑ g ∈ divBox Q \ innerBox n K Q, weight K (n*K) Q g) ≤
      2*K * ∑ g ∈ divBox Q, weight K (n*K) Q g := by
  have hq : 0 < Q := eq.symm ▸ centre_pos n K
  have card : (smallPrimes K).card ≤ K :=
    (card_le_card (filter_subset Nat.Prime (Icc 1 K))).trans (by simp)
  let T := ∑ g ∈ divBox Q, weight K (n*K) Q g
  apply (Nat.mul_le_mul_left _ (walls_cover n K Q _)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ smallPrimes K, (T+T) := by
      apply sum_le_sum
      intro p hp
      rw [Nat.mul_add]
      have low := lower_mass hn hp eq
      exact Nat.add_le_add low ((Nat.mul_le_mul_left _ (reflect_wall hq n K (n*K) p)).trans low)
    _ = 2*(smallPrimes K).card*T := by simp;ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ card)

theorem walls_small {n K Q : ℕ} (hn : 1 ≤ n) (kn : K = 2^n) (eq : Q = centre n K) :
    n*K * (∑ g ∈ divBox Q \ innerBox n K Q, weight K (n*K) Q g) ≤
      ∑ g ∈ divBox Q, weight K (n*K) Q g := by
  have pk : 0 < K := kn.symm ▸ Nat.pow_pos (by decide)
  have nk : n ≤ K := by rw [kn]; exact Nat.lt_two_pow_self.le
  have bound : 2*K*(n*K) ≤ 2^(7*n) := by
    rw [kn] at nk ⊢
    calc
      _ ≤ 2*2^n*(2^n*2^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ nk)
      _ = 2^(1+n+(n+n)) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_left_iff (Nat.mul_pos (by decide : 0 < 2) pk)).mp
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ bound).trans (walls_total hn eq)

end Greedy.Rates
