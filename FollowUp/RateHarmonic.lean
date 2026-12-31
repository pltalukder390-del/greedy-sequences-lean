module

public import FollowUp.RateLoss

/-!
# Counting the relevant multiples at each site

On the part of the interval above M/K there are at most K relevant
lengths. Counting incidences in the other direction bounds the average
number by n+1 for K equal to 2^n.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def arena (K M : ℕ) : Finset ℕ := (Icc 1 M).filter (fun x => M < K*x)

theorem mem_arena {K M x : ℕ} : x ∈ arena K M ↔ (1 ≤ x ∧ x ≤ M) ∧ M < K*x := by
  simp only [arena,mem_filter,mem_Icc]

theorem height_range {K M x : ℕ} (hx : x ∈ arena K M) : 1 ≤ M/x ∧ M/x ≤ K := by
  obtain ⟨⟨lx,ux⟩,lim⟩ := mem_arena.mp hx
  rw [Nat.le_div_iff_mul_le lx,one_mul]
  exact ⟨ux,le_of_lt ((Nat.div_lt_iff_lt_mul lx).mpr lim)⟩

theorem reciprocal_sum (n M : ℕ) :
    (∑ k ∈ Icc 1 (2^n), M/k) ≤ (n+1)*M := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a := 2^n
    have pos : 0 < a := Nat.pow_pos (by decide)
    have e : Icc 1 (2^(n+1)) = Icc 1 a ∪ Ioc a (2*a) := by
      rw [Nat.pow_succ,Nat.mul_comm _ 2]
      ext x
      simp only [mem_union,mem_Icc,mem_Ioc]
      unfold a
      omega
    have dis : Disjoint (Icc 1 a) (Ioc a (2*a)) :=
      disjoint_left.mpr (fun _ h j => (not_lt.mpr (mem_Icc.mp h).2) (mem_Ioc.mp j).1)
    have part : (∑ k ∈ Ioc a (2*a), M/k) ≤ M := by
      calc
        _ ≤ ∑ _k ∈ Ioc a (2*a), M/a := by
          apply sum_le_sum
          intro k hk
          rw [Nat.le_div_iff_mul_le pos]
          exact le_trans (Nat.mul_le_mul_left _ (mem_Ioc.mp hk).1.le) (Nat.div_mul_le_self _ _)
        _ = a*(M/a) := by simp [Nat.card_Ioc,show 2*a-a = a by omega]
        _ ≤ _ := Nat.mul_div_le _ _
    rw [e,sum_union dis,Nat.succ_mul (n+1)]
    exact Nat.add_le_add ih part

theorem height_sum {n K : ℕ} (hk : K = 2^n) (M : ℕ) :
    (∑ x ∈ arena K M, M/x) ≤ (n+1)*M := by
  have sub (x : ℕ) (hx : x ∈ arena K M) : Icc 1 (M/x) ⊆ Icc 1 K := by
    intro k h
    exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (height_range hx).2⟩
  have eq := sum_incidence (D := fun x => Icc 1 (M/x)) sub (fun _ => 1)
  simp [Nat.card_Icc] at eq
  rw [← eq]
  calc
    _ ≤ ∑ k ∈ Icc 1 K, M/k := by
      apply sum_le_sum
      intro k hk
      have hp := (mem_Icc.mp hk).1
      have inc : (arena K M).filter (fun x => k ∈ Icc 1 (M/x)) ⊆ Icc 1 (M/k) := by
        intro x hx
        obtain ⟨hx,h⟩ := mem_filter.mp hx
        have lx := (mem_arena.mp hx).1.1
        have t := (Nat.le_div_iff_mul_le lx).mp (mem_Icc.mp h).2
        exact mem_Icc.mpr ⟨lx,(Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact t)⟩
      simpa [Nat.card_Icc] using card_le_card inc
    _ ≤ _ := by rw [hk]; exact reciprocal_sum n M

theorem index_upper {W g : ℕ} (pw : 0 < W) (pg : 0 < g) (x : ℕ) :
    x < g*W*(index W x g+1) := by
  rw [index,Nat.mul_comm (g*W),← Nat.div_lt_iff_lt_mul (Nat.mul_pos pg pw)]
  omega

theorem index_lower (W x g : ℕ) : g*W*index W x g ≤ x := Nat.mul_div_le _ _

theorem index_ne {W x g d G : ℕ} (pw : 0 < W) (pg : 0 < g)
    (lt : g < d) (hd : d ≤ G) (big : G*G*W ≤ x) : index W x g ≠ index W x d := by
  intro eq
  have h : g*x+x < g*x+x := by
    calc
      _ = (g+1)*x := by ring
      _ ≤ d*x := Nat.mul_le_mul_right _ lt
      _ < d*(g*W*(index W x g+1)) :=
        Nat.mul_lt_mul_of_pos_left (index_upper pw pg x) (by omega)
      _ = g*(d*W*index W x d)+g*d*W := by rw [eq]; ring
      _ ≤ g*x+G*G*W := Nat.add_le_add (Nat.mul_le_mul_left _ (index_lower _ _ _))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_trans lt.le hd) hd))
      _ ≤ _ := Nat.add_le_add_left big _
  exact (lt_irrefl _ h)

theorem Smooth.injective {b : Box} {K L W M x : ℕ} (s : Smooth b K L) (pw : 0 < W)
    (big : K*(b.G*b.G*W) ≤ M) (hx : x ∈ arena K M) :
    Set.InjOn (index W x) ↑b.F := by
  have lim : b.G*b.G*W ≤ x := by
    by_contra! bad
    exact (not_le.mpr (mem_arena.mp hx).2) ((Nat.mul_le_mul_left K bad.le).trans big)
  intro g hg d hd eq
  obtain ⟨pg,ug⟩ := s.bounds g hg
  obtain ⟨pd,ud⟩ := s.bounds d hd
  rcases lt_trichotomy g d with l|e|l
  · exact False.elim (index_ne pw pg l ud lim eq)
  · exact e
  exact False.elim (index_ne pw pd l ug lim eq.symm)

end Greedy.Rates
