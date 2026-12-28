module

public import Conjectures.Nonpositive.Zero
public import Conjectures.Greedy.Counting

/-!
# At zero sum, natural density exists exactly in the periodic case

A macroscopic gap of a greedy sequence forces a fixed jump in the
counting ratio. The converse uses a uniform bound for the error of
any eventually periodic gap word.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy

variable {F : Form} {a : ℕ → ℤ}

private theorem ratio_drop {D x g n : ℤ} (hx : 0 < x) (hg : 2 ≤ g)
    (coarse : g ≤ 4*n) (big : x < D*g) :
    x*(x+g-1) < 8*(D+1)^2 * |x*n-(x+g-1)*n| := by
  have hp : 0 < n := by omega
  have gap : g*g ≤ 8*(n*(g-1)) := by
    calc
      _ ≤ (4*n)*(2*(g-1)) :=
        mul_le_mul coarse (by omega) (by omega) (by omega)
      _ = _ := by ring
  have he : |x*n-(x+g-1)*n| = n*(g-1) := by
    rw [show x*n-(x+g-1)*n = -(n*(g-1)) by ring,abs_neg,abs_of_nonneg (by
      exact mul_nonneg hp.le (by omega))]
  rw [he]
  calc
    _ < ((D+1)*g)*((D+1)*g) := by
      rw [add_mul,one_mul]
      have hq : x+g-1 < D*g+g := by omega
      exact (mul_lt_mul_of_pos_left hq hx).trans
        (mul_lt_mul_of_pos_right (by omega) (by omega))
    _ = (D+1)^2*(g*g) := by ring
    _ ≤ (D+1)^2*(8*(n*(g-1))) := mul_le_mul_of_nonneg_left gap (sq_nonneg _)
    _ = _ := by ring

/-- For every greedy run, existence of natural density already excludes
gaps of any fixed positive fraction of their starting term. -/
theorem relative_from_density (h : F.Run a) (hc : DensityCauchy a)
    (D : ℤ) (hd : 0 ≤ D) : ∃ N : ℕ, ∀ i ≥ N, D*(a (i+1)-a i) ≤ a i := by
  obtain ⟨N,hn⟩ := hc (8*(D+1)^2) (by positivity)
  refine ⟨N.toNat + D.toNat,fun i hi => ?_⟩
  by_contra! big
  have := h.growth i
  have step := h.inc (show i < i+1 by omega)
  have hg : 2 ≤ a (i+1)-a i := by
    by_contra! small
    rw [show a (i+1)-a i = 1 by omega,mul_one] at big
    omega
  have he := hn (a i) (by omega) (a i+(a (i+1)-a i)-1) (by omega)
  rw [count_in_gap h i (by omega) (by omega),count_in_gap h i le_rfl step] at he
  exact (ratio_drop (h.pos _) hg (h.path.coarse i) big).not_ge he

private theorem period_error (h : F.Run a) {b l : ℕ} (hl : 0 < l)
    (per : ∀ i ≥ b, a (i+l+1)-a (i+l) = a (i+1)-a i) :
    ∃ V D : ℤ, 0 < V ∧ 0 ≤ D ∧ ∀ i : ℕ, |V*i-l*a i| ≤ D := by
  let V := a (b+l)-a b
  have hv : 0 < V := sub_pos.mpr (h.inc (by omega))
  have move (i : ℕ) (hi : b ≤ i) : a (i+l) = a i+V := by
    induction i,hi using Nat.le_induction with
    | base => unfold V; omega
    | succ i hi ih =>
      have := per i hi
      rw [show i.succ+l = i+l+1 by omega]
      omega
  let D := V*↑(b+l)+(l:ℤ)*a (b+l)
  have hp := h.pos (b+l)
  refine ⟨V,D,hv,by unfold D; positivity,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases early : i < b+l
    · have hi := h.pos i
      have hu := mul_le_mul_of_nonneg_left (h.inc early).le (Int.natCast_nonneg l)
      have hu' := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr early.le) hv.le
      have hlo := mul_nonneg hv.le (Int.natCast_nonneg i)
      have hlo' := mul_nonneg (Int.natCast_nonneg l) hi.le
      apply abs_le.mpr
      unfold D
      omega
    let j := i-l
    have j_eq : j+l = i := by unfold j; omega
    have hj := ih j (by omega)
    rw [← j_eq, move j (by omega), Nat.cast_add,
      show V*((j:ℤ)+l)-l*(a j+V) = V*j-l*a j by ring]
    exact hj

theorem PeriodicGaps.rational (h : F.Run a) (hp : PeriodicGaps a) : RationalBound a := by
  obtain ⟨b,l,hl,per⟩ := hp
  obtain ⟨V,D,hv,hd,err⟩ := period_error h hl per
  refine ⟨l,V,D+V,by omega,hv,by omega,fun x hx => ?_⟩
  obtain ⟨i,lo,hi⟩ := bracket h hx
  rw [count_in_gap h i lo hi]
  have low := (abs_le.mp (err (i+1))).1
  rw [Nat.cast_succ,mul_add,mul_one] at low
  have up := (abs_le.mp (err i)).2
  have hx₁ := mul_le_mul_of_nonneg_left lo (Int.natCast_nonneg l)
  have hx₂ := mul_le_mul_of_nonneg_left hi.le (Int.natCast_nonneg l)
  apply abs_le.mpr
  rw [mul_add,mul_one]
  omega

theorem density_iff_periodic_zero (h : F.Run a) (hs : F.slope = 0) :
    DensityCauchy a ↔ PeriodicGaps a := by
  have hc := F.cost_nonneg
  exact ⟨fun hd => Form.relative_periodic_zero h hs
    (relative_from_density h hd (F.cost * F.d) (by positivity)),
    fun hp => (hp.rational h).cauchy h⟩

theorem density_iff_rational_zero (h : F.Run a) (hs : F.slope = 0) :
    DensityCauchy a ↔ RationalBound a :=
  ⟨fun hd => ((density_iff_periodic_zero h hs).mp hd).rational h, fun hr => hr.cauchy h⟩

end Greedy
