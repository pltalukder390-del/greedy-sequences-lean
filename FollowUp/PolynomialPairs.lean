module

public import FollowUp.TwoParents

/-!
# A polynomial bound for two rules

The last theorem covers all 56 pairs with coefficient sums 2 and 3
and lengths at most five in Thanh, volume 2, Section 4.3. The degree is
an upper bound. Neither automaticity nor a matching lower bound for
those pairs follows from it.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LocalFactors
open Several Factors

variable {a : ℕ → ℤ} {F G : Form} {s t m n R g : ℕ}

theorem positive_control (f : Rule F) (head : 0 < F.c 0) (inc : StrictMono a)
    (gaps : ∀ i, a (i+1)-a i ≤ g) (size : F.d*g ≤ R) : Controlled F a R := by
  apply narrow f head inc
  intro i
  exact le_trans (Form.rise (x := i) F.d (fun j _ _ => gaps j)) (by exact_mod_cast size)

theorem general_control (f : Rule F) (inc : StrictMono a)
    (gaps : ∀ i, a (i+1)-a i ≤ g) (size : 2*(F.d*g) ≤ R) : Controlled F a R := by
  apply wide f inc
  intro i
  have span := Form.rise (x := i) F.d (fun j _ _ => gaps j)
  exact le_trans (mul_le_mul_of_nonneg_left span (show (0:ℤ) ≤ 2 by decide))
    (by exact_mod_cast size)

theorem positive_shrinks (h : Run F G a) (f : Rule F) (g' : Rule G)
    (head : 0 < F.c 0) (head' : 0 < G.c 0)
    (fs : F.slope = s) (gt : G.slope = t) (low : 2 ≤ m) (ms : m ≤ s) (mt : m ≤ t)
    (gaps : ∀ i, a (i+1)-a i ≤ g) (size : F.d*g ≤ R) (size' : G.d*g ≤ R) :
    Shrinks a s t m R :=
  shrinks h f g' (positive_control f head h.inc gaps size)
    (positive_control g' head' h.inc gaps size') fs gt low ms mt

theorem general_shrinks (h : Run F G a) (f : Rule F) (g' : Rule G)
    (fs : F.slope = s) (gt : G.slope = t) (low : 2 ≤ m) (ms : m ≤ s) (mt : m ≤ t)
    (gaps : ∀ i, a (i+1)-a i ≤ g) (size : 2*(F.d*g) ≤ R) (size' : 2*(G.d*g) ≤ R) :
    Shrinks a s t m R :=
  shrinks h f g' (general_control f h.inc gaps size)
    (general_control g' h.inc gaps size') fs gt low ms mt

theorem Shrinks.exists_polynomial (h : Shrinks a s t m R) :
    ∃ C e : ℕ, ∀ n > 0, count (fun x => Occurs a x) n ≤ C*n^e := by
  let e := (s.lcm t)*capacity R
  refine ⟨capacity R*m^e,e,?_⟩
  intro n hn
  have exp : e ≤ m^e := (Nat.lt_pow_self h.large).le
  rw [mul_assoc,← mul_pow]
  exact h.polynomial exp hn

theorem polynomial_of_gaps (h : Run F G a) (f : Rule F) (g' : Rule G)
    (gaps : ∀ i, a (i+1)-a i ≤ g) :
    ∃ C e : ℕ, ∀ n > 0, count (fun x => Occurs a x) n ≤ C*n^e := by
  have bs := f.large
  have bt := g'.large
  have p : Shrinks a F.slope.toNat G.slope.toNat 2 (2*(F.d*g)+2*(G.d*g)) :=
    general_shrinks h f g' (by omega) (by omega) le_rfl (by omega) (by omega)
      gaps (by omega) (by omega)
  exact p.exists_polynomial

theorem polynomial (h : Run F G a) (f : Rule F) (g' : Rule G)
    (noncritical : 3 ≤ F.slope ∨ 3 ≤ G.slope) :
    ∃ C e : ℕ, ∀ n > 0, count (fun x => Occurs a x) n ≤ C*n^e := by
  apply polynomial_of_gaps (g := 4) h f g'
  rcases noncritical with big|big
  · exact h.swap.gap_four g' f big
  exact h.gap_four f g' big

theorem sums_two_three (h : Run F G a) (f : Rule F) (g' : Rule G)
    (fs : F.slope = 2) (gt : G.slope = 3) (head : 0 < F.c 0) (head' : 0 < G.c 0)
    (len : F.d ≤ 4) (len' : G.d ≤ 4) (n : ℕ) (pos : 0 < n) :
    count (fun x => Occurs a x) n ≤ (2^35+18)*(2*n)^38 := by
  have u : Shrinks a 2 3 2 16 :=
    positive_shrinks h f g' head head' fs gt le_rfl le_rfl (by decide)
      (g := 4) (h.gap_four f g' gt.ge) (by omega) (by omega)
  exact u.polynomial (e := 38) (by decide) pos

end Greedy.LocalFactors
