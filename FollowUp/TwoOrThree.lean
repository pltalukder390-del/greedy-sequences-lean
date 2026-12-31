module

public import FollowUp.BilateralReversal

/-!
# A short proof for OEIS A005242

The rules exclude sums of two or three consecutive selected terms. If
the indicator were eventually periodic, zero in the extension would
have to come from a triple. The first positive integer on one side
would then be missing and have no source. This proof needs no table.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral

variable {b : ℤ → ℤ}

theorem no_zero_pair (p : Pattern 1 2 1 b) (k : ℤ) : leftSum 1 b k ≠ 0 := by
  intro e
  apply p.avoidG k (k+↑(2:ℕ))
  unfold leftSum at e
  rw [rightSum,e,zero_add]

theorem impossible_triple (p : Pattern 1 2 1 b) (z : rightSum 2 1 b (-2)=0) : False := by
  have l := p.left
  have n := p.inc (show (-2:ℤ) < -1 by decide)
  have eq : b (-2)+b (-1)+b 0=0 := z
  have high : 2 < b 0 := by omega
  have hole : ¬ Appears b 1 := p.between (by omega : b (-1) < 1)
    (by change 1 < b 0; omega)
  rcases p.cover _ hole with ⟨k,v⟩|⟨k,v⟩
  · unfold leftSum at v
    by_cases low : k < -1
    · have := p.negative (show k+↑(1:ℕ)<0 by omega)
      have := p.negative (show k<0 by omega)
      omega
    have := p.inc.monotone (show -1 ≤ k by omega)
    have := p.inc.monotone (show 0 ≤ k+↑(1:ℕ) by omega)
    omega
  unfold rightSum at v
  by_cases low : k ≤ -2
  · have := p.inc.monotone low
    have := p.inc.monotone (show k+↑(1:ℕ) ≤ -1 by omega)
    have := p.inc.monotone (show k+↑(2:ℕ) ≤ 0 by omega)
    omega
  have := p.inc.monotone (show -1 ≤ k by omega)
  have := p.inc.monotone (show 0 ≤ k+↑(1:ℕ) by omega)
  have := p.inc.monotone (show 0 ≤ k+↑(2:ℕ) by omega)
  omega

theorem no_pattern_23 (p : Pattern 1 2 1 b) : False := by
  have miss : ¬ Appears b 0 :=
    p.between (y := -1) p.left (by change 0 < b 0; exact p.right)
  rcases p.cover 0 miss with ⟨k,z⟩|⟨k,z⟩
  · exact no_zero_pair p k z
  have loc : k= -2 ∨ k= -1 := by
    unfold rightSum at z
    by_cases hi : 0 ≤ k
    · have := p.positive hi
      have := p.positive (show 0 ≤ k+↑(1:ℕ) by omega)
      have := p.positive (show 0 ≤ k+↑(2:ℕ) by omega)
      omega
    by_cases lo : k < -2
    · have := p.negative (show k<0 by omega)
      have := p.negative (show k+↑(1:ℕ) < 0 by omega)
      have := p.negative (show k+↑(2:ℕ) < 0 by omega)
      omega
    omega
  rcases loc with rfl|rfl
  · exact impossible_triple p z
  apply impossible_triple (p.reverse (by decide))
  have v := reflG (j := 1) (e := 2) (by decide) b (-2)
  rw [show (-1:ℤ)-(-2)-↑(2:ℕ)= -1 by decide,z,neg_zero] at v
  exact v

theorem A005242 {a : ℕ → ℤ} (h : Several.Run (Thirds.marks 1 []) (Thirds.marks 2 [1]) a) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  intro ev
  have q : Pair 1 2 1 a := ⟨by decide,by decide,by decide,h⟩
  obtain ⟨b,⟨p⟩⟩ := q.extension ev
  exact no_pattern_23 (p.pattern q)

end Greedy.Bilateral
