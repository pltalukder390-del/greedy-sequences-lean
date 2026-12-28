module

public import Conjectures.Windows.Intervals

/-!
# Uniform frequencies of words of unrestricted length

The criterion below is the uniform Cauchy criterion for interval averages.
It includes intervals tending to the left, tending to the right, or crossing
the exceptional centers. There is no assumption about a larger machine.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Strip

def UniformFrequency (f : ℤ → ℤ) : Prop :=
  ∀ M : ℤ, 0 < M → ∃ T : ℤ, 0 < T ∧
    ∀ (x y : ℤ) (n m : ℕ), T ≤ n → T ≤ m →
      M*|m*tally f x n - n*tally f y m| ≤ (n:ℤ)*m

private theorem geometric (u : ℤ) (hu : 0 ≤ u) (j : ℕ) :
    (u+j)*u^j ≤ u*(u+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have hi := mul_le_mul_of_nonneg_right ih (show 0 ≤ u+1 by omega)
    have hj : 0 ≤ (j:ℤ)*u^j := by positivity
    linarith

theorem geometric_small {z : ℤ} (hz : 1 ≤ z) (M : ℤ) :
    ∃ j : ℕ, 4*M*(z-1)^j ≤ z^j := by
  by_cases he : z = 1
  · exact ⟨1,by simp [he]⟩
  have h : 0 < z-1 := by omega
  let j := (4*M*(z-1)).toNat
  have hj : 4*M*(z-1) ≤ z-1+(j:ℤ) := by
    have := Int.self_le_toNat (4*M*(z-1))
    unfold j
    omega
  have g := geometric (z-1) h.le j
  rw [sub_add_cancel] at g
  refine ⟨j,le_of_mul_le_mul_left ?_ h⟩
  have big := (mul_le_mul_of_nonneg_right hj (show 0 ≤ (z-1)^j by positivity)).trans g
  linarith

private theorem compare_means {M B w a E x y n m : ℤ}
    (hM : 0 < M) (hB : 0 < B) (hw : 4*M*w ≤ B) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (ln : 4*M*E ≤ n*B) (lm : 4*M*E ≤ m*B)
    (hx : |B*x-a*n| ≤ w*n+E) (hy : |B*y-a*m| ≤ w*m+E) :
    M*|m*x-n*y| ≤ n*m := by
  have top {p q : ℤ} (hp : 0 ≤ p) (h : 4*M*E ≤ p*B) (bound : |B*q-a*p| ≤ w*p+E) :
      2*M*|B*q-a*p| ≤ p*B := by
    have hi := mul_le_mul_of_nonneg_right hw hp
    have big := mul_le_mul_of_nonneg_left bound (show 0 ≤ 4*M by omega)
    linarith
  have h₁ := mul_le_mul_of_nonneg_left (top hn ln hx) hm
  have h₂ := mul_le_mul_of_nonneg_left (top hm lm hy) hn
  have err : B*|m*x-n*y| ≤ m*|B*x-a*n|+n*|B*y-a*m| := by
    rw [← abs_of_pos hB,← abs_mul]
    simp only [abs_of_pos hB]
    rw [show B*(m*x-n*y) = m*(B*x-a*n) - n*(B*y-a*m) by ring]
    simpa only [abs_mul,abs_of_nonneg hm,abs_of_nonneg hn] using
      abs_sub (m*(B*x-a*n)) (n*(B*y-a*m))
  apply le_of_mul_le_mul_left _ hB
  have total := mul_le_mul_of_nonneg_left err hM.le
  linarith only [h₁,h₂,total]

variable {b H : ℕ} {S : Strip b} {f : ℤ → ℤ}

/-- No real-valued limits are needed: all sufficiently long intervals
have average within 1/M of each other, for every positive integer M. -/
theorem Observable.uniform (o : S.Observable H f) (e : S.Exact H)
    (mix : S.Mixing H) {N : ℕ} (tails : ∀ x : ℤ, (N:ℤ) ≤ |x| → S.dom x) :
    UniformFrequency f := by
  obtain ⟨k,z,hz,g⟩ := mix
  have hb : 0 < (b:ℤ) := by have := S.hb; omega
  intro M hM
  have hz' : 1 ≤ (b:ℤ)^k := by have : (0:ℤ) < (b:ℤ)^k := by positivity
                               omega
  obtain ⟨j,hw⟩ := geometric_small hz' M
  rw [← pow_mul] at hw
  obtain ⟨a,ha,hab,win⟩ := contraction o e hz g j
  let B := b^(k*j)
  let E := (2*N+7:ℤ)*B^2
  have pos : 0 < B := pow_pos (by omega) _
  have bound (x : ℤ) (n : ℕ) :
      |(B:ℤ)*tally f x n - a*n| ≤ ((b:ℤ)^k-1)^j*n + E := by
    apply interval_bound o.bits pos ha (pow_nonneg (by omega) _)
    · simpa [B] using hab
    · intro q hq
      simpa [B,block] using win q (tails q hq)
  refine ⟨4*M*E+1,by unfold E; positivity,?_⟩
  intro x y n m hn hm
  have large {u : ℕ} (hu : 4*M*E+1 ≤ u) : 4*M*E ≤ (u:ℤ)*B := by
    have h₁ : (1:ℤ) ≤ B := by omega
    have val := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg u)
    omega
  exact compare_means (B := B) (w := ((b:ℤ)^k-1)^j) hM (by omega) (by simpa [B] using hw) (by omega) (by omega)
    (large hn) (large hm) (bound x n) (bound y m)

/-- The word starting at x is read in increasing order. On the reflected
negative ray this counts the reversed word of the original sequence. -/
noncomputable def markWord (S : Strip b) (w : List Bool) (x : ℤ) : ℤ := by
  classical
  exact if ∀ i : Fin w.length, (S.bit (x+i.val) ↔ w.get i = true) then 1 else 0

theorem observe_word (S : Strip b) (H : ℕ) (w : List Bool) :
    (S.core w.length).Observable (H+w.length) (S.markWord w) := by
  constructor
  · intro x
    unfold markWord
    split <;> omega
  intro x y _ _ eq
  classical
  unfold markWord
  apply if_congr _ rfl rfl
  apply forall_congr'
  intro i
  have hi : |(i.val:ℤ)| ≤ ↑(H+w.length) := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; have := i.isLt; omega
  exact iff_congr (eq _ hi) Iff.rfl

theorem all_words (e : S.Exact H) (mix : S.Mixing H) {N : ℕ}
    (tails : ∀ x : ℤ, (N:ℤ) ≤ |x| → S.dom x) (w : List Bool) :
    UniformFrequency (S.markWord w) := by
  apply (observe_word S H w).uniform (e.enlarge _) ((mixing_core e _).mp mix) (N := N+w.length)
  intro x hx i hi
  apply tails
  have hh := abs_sub (x+i) i
  rw [add_sub_cancel_right] at hh
  omega

end Greedy.Strip
