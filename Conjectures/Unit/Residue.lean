module

public import Conjectures.Greedy.Automatic

/-!
# An obstruction to long arithmetic progressions in the selected set

Suppose all earlier coefficients except c_r are divisible by the last
coefficient.  At slope one, a value from a completed window is congruent
to its rth entry.  A long progression of the same step as the absolute
last coefficient forces one output into the sequence.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Form

def ResidueCondition (F : Form) : Prop :=
  ∃ r < F.d, ∀ j < F.d, j ≠ r → F.last ∣ F.c j

def tolerance (F : Form) : ℤ := (2*F.cost+1)*(F.d : ℤ)

variable {F : Form} {a : ℕ → ℤ}

theorem tolerance_ge (F : Form) : (F.d : ℤ) ≤ F.tolerance := by
  unfold tolerance
  linarith [mul_nonneg F.cost_nonneg (Int.natCast_nonneg F.d)]

theorem tolerance_nonneg (F : Form) : 0 ≤ F.tolerance :=
  (Int.natCast_nonneg F.d).trans F.tolerance_ge

theorem residue_at (hs : F.slope = 1) {r : ℕ}
    (hr : ∀ j < F.d, j ≠ r → F.last ∣ F.c j) (a : ℕ → ℤ) (k : ℕ) :
    |F.last| ∣ F.value a k - a (k+r) := by
  have he : F.value a k - a (k+r) =
      (∑ j ∈ range F.d, F.c j * (a (k+j)-a (k+r))) + F.last * (a (k+F.d)-a (k+r)) := by
    unfold value trial
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    unfold slope at hs
    linarith [congrArg (· * a (k+r)) hs]
  rw [he, abs_dvd]
  apply dvd_add _ (dvd_mul_right _ _)
  apply dvd_sum
  intro j hj
  by_cases heq : j = r
  · simp [heq]
  exact dvd_mul_of_dvd_left (hr j (mem_range.mp hj) heq) _

/-- d successive increments along an occupied progression require
at least d increments in the term index. -/
theorem index_span (ha : StrictMono a) {q : ℤ} (hq : 0 < q)
    {u v d : ℕ} (hv : a v = a u + (d : ℤ)*q)
    (all : ∀ t : ℕ, t ≤ d → Occurs a (a u+(t : ℤ)*q)) : u+d ≤ v := by
  induction d generalizing v with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero] at hv
    exact Nat.le_of_eq (ha.injective hv.symm)
  | succ d ih =>
    obtain ⟨w,hw⟩ := all d (by omega)
    have ht := ih hw (fun t h => all t (by omega))
    have hl : w < v := by
      apply ha.lt_iff_lt.mp
      rw [hv,hw,Nat.cast_add,Nat.cast_one,add_mul]
      linarith
    omega

/-- A progression centered at z, with the indicated radius, cannot
be contained in the chosen terms. Both directions are needed when
the distinguished residue is an interior column. -/
theorem missing_progression (h : F.Run a) (hs : F.slope = 1) (hc : F.ResidueCondition)
    (z : ℤ) : ∃ j : ℤ, |j| ≤ F.tolerance ∧ ¬ Occurs a (z+|F.last| * j) := by
  obtain ⟨r,hr,hr'⟩ := hc
  let q := |F.last|
  have hq : 0 < q := abs_pos.mpr F.last_ne
  have hd := F.tolerance_ge
  by_contra! all
  have occ (j : ℤ) (hj : -(F.d : ℤ) ≤ j ∧ j ≤ F.d) : Occurs a (z+j*q) := by
    rw [mul_comm j]
    exact all _ (abs_le.mpr (by omega))
  obtain ⟨u,hu⟩ := occ (-(F.d : ℤ)) (by omega)
  obtain ⟨n,hn⟩ := occ 0 (by omega)
  obtain ⟨v,hv⟩ := occ (F.d : ℤ) (by omega)
  rw [zero_mul,add_zero] at hn
  have hlo : u+F.d ≤ n := by
    apply index_span h.inc hq (by rw [hn,hu]; ring)
    intro t ht
    rw [hu,show z+(-(F.d : ℤ))*q+t*q = z+((t : ℤ)-F.d)*q by ring]
    exact occ _ (by omega)
  have hhi : n+F.d ≤ v := by
    apply index_span h.inc hq (by rw [hn,hv])
    intro t ht
    rw [hn]
    exact occ _ (by omega)
  let k := n-r
  have hk : k+r = n := by unfold k; omega
  have hm : z-(F.d : ℤ)*q ≤ a k := by
    have := h.inc.monotone (show u ≤ k by unfold k; omega)
    rw [hu,neg_mul] at this
    omega
  have hp : a (k+F.d) ≤ z+(F.d : ℤ)*q := by
    rw [← hv]
    exact h.inc.monotone (by unfold k; omega)
  have he : a k ≤ z := by
    rw [← hn]
    exact h.inc.monotone (by unfold k; omega)
  have hb : |F.value a k-z| ≤ F.tolerance*q := by
    have hw := abs_le.mp (value_error (F := F) h.inc k)
    rw [hs,one_mul] at hw
    have hh := mul_le_mul_of_nonneg_left
      (show a (k+F.d)-a k ≤ 2*((F.d : ℤ)*q) by omega) F.cost_nonneg
    have hdq := mul_nonneg (Int.natCast_nonneg F.d) hq.le
    unfold tolerance
    exact abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have dvd := residue_at hs hr' a k
  rw [hk,hn] at dvd
  obtain ⟨j,hj⟩ := dvd
  change F.value a k-z = q*j at hj
  have hj' : |j| ≤ F.tolerance := by
    rw [hj,abs_mul,abs_of_pos hq,mul_comm q] at hb
    exact le_of_mul_le_mul_right hb hq
  obtain ⟨l,hl⟩ := all j hj'
  apply h.avoids k l
  change a l = z+q*j at hl
  omega

/-- A block of consecutive candidates always contains one passing R3. -/
theorem escape (h : F.Run a) (hs : F.slope = 1) (hc : F.ResidueCondition)
    (k : ℕ) (x : ℤ) : ∃ j : ℤ, |j| ≤ F.tolerance ∧ ¬ Occurs a (F.trial a k (x+j)) := by
  obtain ⟨j,hj,no⟩ := missing_progression h hs hc (F.trial a k x)
  by_cases hp : 0 ≤ F.last
  · refine ⟨j,hj,?_⟩
    rw [abs_of_nonneg hp] at no
    convert no using 2
    unfold trial
    ring
  · refine ⟨-j,by simpa using hj,?_⟩
    rw [abs_of_neg (by omega : F.last < 0)] at no
    convert no using 2
    unfold trial
    ring

end Greedy.Form
