module

public import Conjectures.Nonpositive.Transport

/-!
# A criterion for eventual periodicity at zero coefficient sum

At a quiet step a large gap forces a long arithmetic progression among
the terms. It therefore forces a short window arbitrarily far to the
right. A repeated normalized short window yields periodicity.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Form

variable {F : Form} {a : ℕ → ℤ} {k : ℕ}

theorem Quiet.progression (h : F.Run a) (hq : F.Quiet a k) (hd : 0 < F.d)
    (s : ℕ) (hgap : s+1 < a (k+F.d)-a (k+F.d-1)) :
    ∃ z : ℤ, ∀ t : ℕ, t ≤ s → Occurs a (z+t*|F.last|) := by
  let p := a (k+F.d-1)
  by_cases hl : 0 ≤ F.last
  · refine ⟨F.trial a k (p+1),fun t ht => ?_⟩
    rw [abs_of_nonneg hl,show F.trial a k (p+1)+t*F.last =
      F.trial a k (p+1+t) by unfold trial; ring]
    exact Quiet.rejected h hq hd (by unfold p; omega) (by unfold p; omega)
  · refine ⟨F.trial a k (p+1+s),fun t ht => ?_⟩
    rw [abs_of_neg (by omega : F.last < 0),show F.trial a k (p+1+s)+t*(-F.last) =
      F.trial a k (p+1+s-t) by unfold trial; ring]
    exact Quiet.rejected h hq hd (by unfold p; omega) (by unfold p; omega)

theorem short_from_progression (ha : StrictMono a) (q : ℤ) (hq : 0 < q)
    (N d : ℕ) {z : ℤ} (all : ∀ t : ℕ, t ≤ N+d → Occurs a (z+t*q)) :
    ∃ i ≥ N, a (i+d) - a i ≤ d*q := by
  obtain ⟨u,hu⟩ := all 0 (by omega)
  obtain ⟨i,hi⟩ := all N (by omega)
  obtain ⟨v,hv⟩ := all (N+d) le_rfl
  rw [Nat.cast_zero,zero_mul,add_zero] at hu
  have hi' : u+N ≤ i := by
    apply index_span ha hq (by rw [hu,hi])
    intro t ht
    rw [hu]
    exact all _ (by omega)
  have hv' : i+d ≤ v := by
    apply index_span ha hq (by rw [hi,hv,Nat.cast_add]; ring)
    intro t ht
    rw [hi,show z+N*q+t*q = z+↑(N+t)*q by push_cast; ring]
    exact all _ (by omega)
  refine ⟨i,by omega,?_⟩
  have hh := ha.monotone hv'
  rw [hv,Nat.cast_add,add_mul] at hh
  omega

theorem bounded_periodic_zero (h : F.Run a) (hs : F.slope = 0)
    {B : ℤ} (gaps : ∀ i, a (i+1)-a i ≤ B) : PeriodicGaps a := by
  have hr : F.Relative a := by
    refine ⟨(F.cost*F.d*B).toNat,fun i hi => ?_⟩
    have hc := F.cost_nonneg
    have := mul_le_mul_of_nonneg_left (gaps i) (show 0 ≤ F.cost*F.d by positivity)
    have := h.growth i
    omega
  obtain ⟨T,quiet⟩ := quiet_of_relative h hs hr
  apply periodic_of_frequent_short h hs quiet (D := F.d*B)
  intro n
  exact ⟨n,le_rfl,rise _ (fun i _ _ => gaps i)⟩

theorem relative_periodic_zero (h : F.Run a) (hs : F.slope = 0) (hr : F.Relative a) :
    PeriodicGaps a := by
  obtain ⟨T,quiet⟩ := quiet_of_relative h hs hr
  by_cases bounded : ∃ B : ℤ, ∀ i, a (i+1)-a i ≤ B
  · obtain ⟨_,hb⟩ := bounded
    exact bounded_periodic_zero h hs hb
  push Not at bounded
  apply periodic_of_frequent_short h hs quiet (D := F.d*|F.last|)
  intro N
  have hd := zero_len hs
  obtain ⟨i,hi⟩ := bounded (a (T+F.d) + ↑(N+F.d) + 1)
  have ht : T+F.d ≤ i := by
    by_contra! hlt
    have := h.inc.monotone (show i+1 ≤ T+F.d by omega)
    have := h.pos i
    omega
  let k := i+1-F.d
  have hk : k+F.d = i+1 := by unfold k; omega
  have hg : (↑(N+F.d):ℤ)+1 < a (k+F.d)-a (k+F.d-1) := by
    rw [hk,Nat.add_sub_cancel]
    have := h.pos (T+F.d)
    omega
  obtain ⟨z,hz⟩ := Quiet.progression h (quiet k (by omega)) hd (N+F.d) hg
  exact short_from_progression h.inc _ (abs_pos.mpr F.last_ne) N F.d hz

/-- If periodicity fails, macroscopic gaps occur arbitrarily late. -/
theorem large_zero (h : F.Run a) (hs : F.slope = 0) (hn : ¬ PeriodicGaps a) (N : ℕ) :
    ∃ i ≥ N, a i < F.cost*F.d * (a (i+1)-a i) := by
  by_contra! bad
  exact hn (relative_periodic_zero h hs ⟨N,bad⟩)

end Greedy.Form
