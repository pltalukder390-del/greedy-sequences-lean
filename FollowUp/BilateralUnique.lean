module

public import FollowUp.BilateralReversal

/-!
# A central block determines the complete two-sided solution

There is no periodicity hypothesis. A first different positive term
would be an output from an already shared window. Reflect to the left.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral.Pattern

variable {b c : ℤ → ℤ} {m d e j : ℕ} {n : ℤ}

theorem right_le (p : Pattern d e j b) (q : Pattern d e j c)
    (fd : d ≤ m) (ge : e ≤ m) (le : j ≤ e) (hn : (m:ℤ) ≤ n)
    (same : ∀ i : ℤ, -↑m ≤ i → i < n → b i = c i) (pos : 0 < m) :
    b n ≤ c n := by
  by_contra! bad
  have lo := q.inc (show n-1<n by omega)
  rw [← same _ (by omega) (by omega)] at lo
  have miss := p.between lo (by rwa [sub_add_cancel] : c n < b (n-1+1))
  have cn := q.positive (show 0 ≤ n by omega)
  rcases p.cover _ miss with ⟨k,u⟩|⟨k,u⟩
  · unfold leftSum at u
    have low : -(m:ℤ) ≤ k := by
      by_contra! t
      have := p.negative (show k+d < 0 by omega)
      have := p.negative (show k < 0 by omega)
      omega
    have high : k+d < n := by
      by_contra! t
      have := p.inc.monotone t
      have := p.positive (show 0 ≤ k by omega)
      omega
    rw [same k low (by omega),same _ (by omega) high] at u
    exact q.avoidF k n u
  unfold rightSum at u
  have low : -(m:ℤ) ≤ k := by
    by_contra! t
    have := p.negative (show k+e < 0 by omega)
    have := p.negative (show k+j < 0 by omega)
    have := p.negative (show k < 0 by omega)
    omega
  have high : k+e < n := by
    by_contra! t
    have := p.inc.monotone t
    have := p.positive (show 0 ≤ k by omega)
    have := p.positive (show 0 ≤ k+j by omega)
    omega
  rw [same k low (by omega),same (k+j) (by omega) (by omega),same _ (by omega) high] at u
  exact q.avoidG k n u

theorem right_equal (p : Pattern d e j b) (q : Pattern d e j c)
    (fd : d ≤ m) (ge : e ≤ m) (le : j ≤ e) (pos : 0 < m)
    (same : ∀ i : ℤ, -↑m ≤ i → i < m → b i = c i) (i : ℤ) (lo : 0 ≤ i) :
    b i = c i := by
  suffices ∀ z : ℕ, b z = c z by simpa [Int.toNat_of_nonneg lo] using this i.toNat
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases hz : z<m
    · exact same _ (by omega) (by omega)
    have v (k : ℤ) (l : -(m:ℤ) ≤ k) (r : k < z) : b k=c k := by
      by_cases low : k < 0
      · exact same _ l (by omega)
      simpa [Int.toNat_of_nonneg (by omega : 0 ≤ k)] using ih k.toNat (by omega)
    exact le_antisymm (p.right_le q fd ge le (by omega) v pos)
      (q.right_le p fd ge le (by omega) (fun _ l r => (v _ l r).symm) pos)

theorem unique (p : Pattern d e j b) (q : Pattern d e j c)
    (fd : d ≤ m) (ge : e ≤ m) (le : j ≤ e) (pos : 0 < m)
    (same : ∀ i : ℤ, -↑m ≤ i → i < m → b i = c i) : b=c := by
  funext i
  by_cases lo : 0 ≤ i
  · exact p.right_equal q fd ge le pos same i lo
  have r (k : ℤ) (l : -(m:ℤ) ≤ k) (u : k < m) : reflect b k = reflect c k := by
    unfold reflect
    rw [same _ (by omega) (by omega)]
  have v := (p.reverse le).right_equal (q.reverse le) fd ge (Nat.sub_le ..) pos
    r (-1-i) (by omega)
  simpa [reflect] using v

end Greedy.Bilateral.Pattern
