module

public import FollowUp.Spacing

/-!
# Gaps for the three examples of Chapter 9

The two short output progressions of the sum rule that could surround
an even output are forced to share their middle term. This is incompatible
with any positive two-term rule having coefficient sum four.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.ShortGaps
open Several

def S : Form := weights 1 1 (by decide)
def T : Form := weights 1 3 (by decide)
def U : Form := weights 4 4 (by decide)
def V : Form := weights 1 2 (by decide)

theorem s_rule : Rule S := weights_rule (by decide)
theorem t_rule : Rule T := weights_rule (by decide)
theorem u_rule : Rule U := weights_rule (by decide)
theorem v_rule : Rule V := weights_rule (by decide)
theorem s_slope : S.slope = 2 := by rw [S,weights_slope]; norm_num
theorem t_slope : T.slope = 4 := by rw [T,weights_slope]; norm_num
theorem u_slope : U.slope = 8 := by rw [U,weights_slope]; norm_num
theorem v_slope : V.slope = 3 := by rw [V,weights_slope]; norm_num

theorem valS (a : ℕ → ℤ) (j : ℕ) : S.value a j = a j + a (j+1) := by
  simp [S,weights_value]

theorem valT (a : ℕ → ℤ) (j : ℕ) : T.value a j = a j + 3*a (j+1) := by
  simp [T,weights_value]

theorem valU (a : ℕ → ℤ) (j : ℕ) : U.value a j = 4*S.value a j := by
  rw [valS,U,weights_value]
  push_cast
  ring

variable {a : ℕ → ℤ} {x : ℤ} {G : Form}

/-- Two sums at distance two pin down three consecutive selected integers. -/
theorem sum_neighbors (inc : StrictMono a) (lo : Output S a x)
    (hi : Output S a (x+2)) :
    ∃ m, x+1 = 2*m ∧ Occurs a (m-1) ∧ Occurs a m ∧ Occurs a (m+1) := by
  obtain ⟨i,ei⟩ := lo
  obtain ⟨j,ej⟩ := hi
  have lt : i < j := (s_rule.ordered inc).lt_iff_lt.mp (by omega)
  have e := inc.monotone (show i+1 ≤ j from lt)
  have u := inc (show i < i+1 by omega)
  have v := inc (show j < j+1 by omega)
  rw [valS] at ei ej
  exact ⟨a j,by omega,⟨i,by omega⟩,⟨j,rfl⟩,⟨j+1,by omega⟩⟩

/-- When the second rule has sum four the possible even outputs all
force a first-rule hole within one unit of half the output. -/
theorem sum_four (h : Run S G a) (q : Rule G) (four : G.slope = 4)
    (shape : ∀ j, G.value a j = a j + 3*a (j+1) ∨
      G.value a j = 2*a j + 2*a (j+1) ∨ G.value a j = 3*a j + a (j+1))
    (i : ℕ) : a (i+1)-a i ≤ 3 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_contra! bad
    have := h.pos i
    obtain ⟨l,⟨j,ej⟩,r⟩ := h.triple s_rule q (by omega) (x := a i+1) (by omega)
      (h.between (i := i) (by omega) (by omega))
      (h.between (i := i) (by omega) (by omega))
      (h.between (i := i) (by omega) (by omega))
    obtain ⟨m,eq,u,v,w⟩ := sum_neighbors h.inc l r
    have pos := h.pos j
    have lt := h.inc (show j < j+1 by omega)
    have pat := shape j
    have before : j+1 < i+1 := h.inc.lt_iff_lt.mp (by omega)
    have small := ih j (by omega)
    have no := h.omit s_rule.forward (show Output S a (S.value a j) from ⟨j,rfl⟩)
    have near : S.value a j = m-1 ∨ S.value a j = m ∨ S.value a j = m+1 := by
      rw [valS]
      omega
    rcases near with e|e|e
    · exact no (e.symm ▸ u)
    · exact no (e.symm ▸ v)
    exact no (e.symm ▸ w)

theorem sum_four_positive {p q : ℕ} (pos : 0 < p) (pos' : 0 < q)
    (four : p+q = 4) (h : Run S (weights p q pos') a) (i : ℕ) :
    a (i+1)-a i ≤ 3 := by
  refine sum_four h (weights_rule (by omega)) (by rw [weights_slope]; omega) ?_ i
  intro j
  rw [weights_value]
  rcases (show p=1 ∧ q=3 ∨ p=2 ∧ q=2 ∨ p=3 ∧ q=1 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

theorem gapST (h : Run S T a) (i : ℕ) : a (i+1)-a i ≤ 3 :=
  sum_four h t_rule t_slope (fun j => .inl (valT a j)) i

theorem gapTU (h : Run T U a) (i : ℕ) : a (i+1)-a i ≤ 3 :=
  h.gap_three t_rule u_rule (by rw [t_slope]; decide) (by rw [u_slope]; decide) i

theorem gapVT (h : Run V T a) (i : ℕ) : a (i+1)-a i ≤ 3 :=
  h.gap_three v_rule t_rule v_slope.ge (by rw [t_slope]; decide) i

end Greedy.ShortGaps
