module

public import FollowUp.SuccessiveResidues

/-!
# Every two-sided solution selects zero

In the oriented interval the long output is strictly negative and
the short output is strictly positive. This excludes zero from the
list of holes. The statement does not assume periodicity.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive
open Several Finset

variable {r : ℕ} {b : ℤ → ℤ} {k x y : ℤ}

theorem Crossing.zero (p : Crossing r b k) : Selected b 0 := by
  have w := p.middle
  have t := p.last
  have h : win r b (k+1) < -b k := by
    rcases p.shape with v|v <;> omega
  by_contra no
  have v := (p.small p.below).cover 0 (by omega) t.le no
  rw [win_first r b k] at v
  omega

theorem System.zero (p : System r b) : Selected b 0 := by
  obtain ⟨c,i,rfl|rfl,q⟩ := p.orient
  · exact q.zero
  obtain ⟨k,v⟩ := q.zero
  exact ⟨-k,by simpa [rev] using v⟩

theorem spacing (inc : StrictMono b) {i : ℤ} (h : i < k) (r : ℕ) :
    win r b i + r ≤ win r b k := by
  have u (j : ℕ) (_ : j ∈ range r) : b (i+j)+1 ≤ b (k+j) := inc (by omega)
  have v := sum_le_sum u
  simpa only [win,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] using v

theorem apart (inc : StrictMono b) (hr : 0 < r) (u : Generated r b x)
    (v : Generated r b y) (h : x < y) : x+r ≤ y := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  exact spacing inc ((ordered inc hr).lt_iff_lt.mp h) r

theorem no_close (inc : StrictMono b) (hr : 3 ≤ r) (u : Generated r b x)
    (v : Generated r b y) (l : x ≤ y+2) (h : y ≤ x+2) : x=y := by
  have a : 0 < r := by omega
  rcases lt_trichotomy x y with t|t|t
  · have := apart inc a u v t
    omega
  · exact t
  have := apart inc a v u t
  omega

theorem System.gap (p : System r b) (hr : 3 ≤ r) (i : ℤ) : b (i+1) ≤ b i+3 := by
  by_contra! large
  have hole (x : ℤ) (lo : b i < x) (hi : x < b (i+1)) :
      Generated r b x ∨ Generated (r+1) b x := by
    apply p.cover
    rintro ⟨j,rfl⟩
    have := p.inc.lt_iff_lt.mp lo
    have := p.inc.lt_iff_lt.mp hi
    omega
  have a := hole (b i+1) (by omega) (by omega)
  have z := hole (b i+2) (by omega) (by omega)
  have w := hole (b i+3) (by omega) (by omega)
  have hr' : 3 ≤ r+1 := by omega
  rcases a with h|h
  · have t := z.resolve_left (fun q => by have := no_close p.inc hr h q (by omega) (by omega); omega)
    have v := w.resolve_left (fun q => by have := no_close p.inc hr h q (by omega) (by omega); omega)
    have := no_close p.inc hr' t v (by omega) (by omega)
    omega
  have t := z.resolve_right (fun q => by have := no_close p.inc hr' h q (by omega) (by omega); omega)
  have v := w.resolve_right (fun q => by have := no_close p.inc hr' h q (by omega) (by omega); omega)
  have := no_close p.inc hr t v (by omega) (by omega)
  omega

theorem slope (hr : 2 ≤ r) : (consecutive r).slope=r := by
  simp [consecutive,Form.slope]
  omega

end Greedy.Successive
