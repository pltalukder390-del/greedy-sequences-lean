module

public import Conjectures.Spectral.Aligned

/-!
# Long blocks with both signs of discrepancy cannot have a short period

One complete period changes the discrepancy by a fixed amount. The sign
of that change bounds one of the two excursions, independently of length.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spectral

variable {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ}

theorem diff (b : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    err b a (i+1) - err b a i = (b:ℤ)+1-b * delta a i := by
  unfold err delta
  push_cast
  ring

private theorem short (h : (pair t ht).Run a) (i r : ℕ) :
    |err (radix t) a (i+r)-err (radix t) a i| ≤ (radix t:ℤ)*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb := base_lb ht
    have hg : 1 ≤ delta a (i+r) ∧ delta a (i+r) ≤ 2 :=
      ⟨by have := h.inc (show i+r < i+r+1 by omega); unfold delta; omega, gap h _⟩
    have eq := diff (radix t) a (i+r)
    have h1 := mul_le_mul_of_nonneg_left hg.1 (Int.natCast_nonneg (radix t))
    have h2 := mul_le_mul_of_nonneg_left hg.2 (Int.natCast_nonneg (radix t))
    rw [← Nat.add_assoc,Nat.cast_succ,mul_add,mul_one]
    rw [abs_le] at *
    omega

private theorem drift (h : (pair t ht).Run a) {J d M : ℕ} (hd : 0 < d)
    (per : ∀ r < M, delta a (J+r) = delta a (J+r+d)) :
    (∀ r < M, err (radix t) a J - (radix t:ℤ)*d ≤ err (radix t) a (J+r)) ∨
    (∀ r < M, err (radix t) a (J+r) ≤ err (radix t) a J + (radix t:ℤ)*d) := by
  let e := err (radix t) a
  have change (r : ℕ) (hr : r < M) : e (J+r+d)-e (J+r) = e (J+d)-e J := by
    induction r with
    | zero => simp
    | succ r ih =>
      have he := ih (by omega)
      have h1 := diff (radix t) a (J+r)
      have h2 := diff (radix t) a (J+r+d)
      rw [per r (by omega)] at h1
      rw [show J+(r+1)+d = J+r+d+1 by omega,← Nat.add_assoc J]
      unfold e at *
      omega
  have small (r : ℕ) (hr : r < d) :
      |e (J+r)-e J| ≤ (radix t:ℤ)*d :=
    (short h J r).trans (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _))
  rcases le_total (e J) (e (J+d)) with up|down
  · left
    intro r hr
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hd' : r < d
      · have := (abs_le.mp (small r hd')).1
        unfold e at *
        omega
      have h1 := ih (r-d) (by omega) (by omega)
      have h2 := change (r-d) (by omega)
      rw [show J+(r-d)+d = J+r by omega] at h2
      unfold e at *
      omega
  right
  intro r hr
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hd' : r < d
    · have := (abs_le.mp (small r hd')).2
      unfold e at *
      omega
    have h1 := ih (r-d) (by omega) (by omega)
    have h2 := change (r-d) (by omega)
    rw [show J+(r-d)+d = J+r by omega] at h2
    unfold e at *
    omega

theorem no_short_period (h : (pair t ht).Run a) {i J d l : ℕ} (hd : 0 < d)
    (wide : radix t * d < l)
    (start : a J = (radix t:ℤ)^(2*l)*a i)
    (per : ∀ r < radix t^(2*l), delta a (J+r) = delta a (J+r+d)) : False := by
  obtain ⟨v,hv,ev⟩ := square_lift h i l
  have eq : v = J := h.inc.injective (hv.trans start.symm)
  subst v
  have loc {z : ℤ} (hz : z = 1 ∨ z = -1) :
      ∃ r < radix t^(2*l), err (radix t) a (J+r) = err (radix t) a J+l*z := by
    obtain ⟨j,lo,hi,ej⟩ := excursions h i l hz
    rw [← start] at lo
    rw [mul_add,mul_one,← start] at hi
    have le := h.inc.le_iff_le.mp lo
    have gl : a (J+(j-J))-a J ≥ ((j-J:ℕ):ℤ) := by
      have hu := Form.rise (p := fun u => -a u) (x := J) (B := -1) (j-J)
        (fun m _ _ => by have := h.inc (show m < m+1 by omega); omega)
      omega
    rw [Nat.add_sub_of_le le] at gl
    rw [← Nat.cast_pow] at hi
    exact ⟨j-J,by omega,by rw [Nat.add_sub_of_le le,ev,ej]⟩
  have w : (radix t:ℤ)*d < l := by exact_mod_cast wide
  rcases drift h hd per with low|high
  · obtain ⟨r,hr,he⟩ := loc (z := -1) (Or.inr rfl)
    have := low r hr
    omega
  obtain ⟨r,hr,he⟩ := loc (z := 1) (Or.inl rfl)
  have := high r hr
  omega

end Greedy.Spectral
