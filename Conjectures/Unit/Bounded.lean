module

public import Conjectures.Unit.Active
public import Conjectures.Unit.Periodic

/-!
# Eventual periodicity at slope one for two coefficient classes

We use only a local condition on (R3): each block of nearby trials has
one that avoids the past. The scarcity of active outputs deals with
(R1), and (R2) can remove at most one point.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Form

def Escapes (F : Form) (a : ℕ → ℤ) : Prop :=
  ∀ k x, (∀ i < k+F.d, a i < x) →
    ∃ j : ℤ, |j| ≤ F.tolerance ∧ ∀ i < k+F.d, F.trial a k (x+j) ≠ a i

def PrefixNonpositive (F : Form) : Prop :=
  ∀ m ≤ F.d, (∑ i ∈ range m, F.c i) ≤ 0

variable {F : Form} {a : ℕ → ℤ}

theorem escapes_of_residue (h : F.Run a) (hs : F.slope = 1)
    (hc : F.ResidueCondition) : F.Escapes a := by
  intro k x _
  obtain ⟨j,hj,hm⟩ := escape h hs hc k x
  exact ⟨j,hj,fun i _ he => hm ⟨i,he.symm⟩⟩

private theorem partial_le (ha : StrictMono a) (hp : F.PrefixNonpositive)
    (k m : ℕ) (hm : m ≤ F.d) (x : ℤ) (hx : ∀ i < m, a (k+i) ≤ x) :
    (∑ i ∈ range m, F.c i) * x ≤ ∑ i ∈ range m, F.c i * a (k+i) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hl := ih (by omega) (a (k+m)) (fun i hi => ha.monotone (by omega))
    have hu := mul_le_mul_of_nonpos_left (hx m (by omega)) (hp _ hm)
    refine hu.trans ?_
    rw [sum_range_succ,sum_range_succ,add_mul]
    exact add_le_add_left hl _

theorem escapes_of_prefix (h : F.Run a) (hs : F.slope = 1)
    (hp : F.PrefixNonpositive) : F.Escapes a := by
  intro k x hx
  refine ⟨0,by simpa using F.tolerance_nonneg,fun i hi => ?_⟩
  have hl := partial_le h.inc hp k F.d le_rfl x (fun r hr => (hx _ (by omega)).le)
  have he : x ≤ F.trial a k (x+0) := by
    unfold trial
    unfold slope at hs
    linarith [congrArg (· * x) hs]
  exact (lt_of_lt_of_le (hx _ hi) he).ne'

/-- Every possible center would have to lie in a translate of
[-tolerance, tolerance] by an active output or the unique fixed point.
The product set of these possible witnesses is too small. -/
theorem unit_next (h : F.Run a) (hs : F.slope = 1) (hr : F.Escapes a)
    {n k : ℕ} (hk : k+F.d = n+1) (past : ∀ i < n, a (i+1)-a i ≤ F.unitGap) :
    a (n+1)-a n ≤ F.unitGap := by
  let T := F.tolerance
  let G := F.unitGap
  let p := a n
  let old := (F.active a k p).image (F.value a)
  let fixed := (Ioc p (p+G)).filter (fun x => F.trial a k x = x)
  let centers := Ioc (p+T) (p+G-T)
  let shifts := Icc (-T) T
  have ht : 0 ≤ T := F.tolerance_nonneg
  have hw : 0 < F.unitWidth := F.unitWidth_pos
  have hcard : (fixed.card : ℤ) ≤ 1 := by
    have hl : fixed.card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      fixed_unique (h.accepts k).2.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    omega
  have htotal : ((old ∪ fixed).card : ℤ) ≤ 2*(F.cost*F.unitThreshold+5)-2 := by
    have := card_union_le old fixed
    have hu : old.card ≤ (F.active a k p).card := card_image_le
    have hb := active_bound h hs hk past
    unfold p at *
    omega
  by_contra! bad
  have cover : centers ⊆ ((old ∪ fixed) ×ˢ shifts).image (fun z => z.1-z.2) := by
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
    have hlow (i) (hi : i < k+F.d) : a i < x := by
      have : a i ≤ p := h.inc.monotone (by omega)
      omega
    obtain ⟨j,hj,htrial⟩ := hr k x hlow
    have hjs : j ∈ shifts := mem_Icc.mpr (abs_le.mp hj)
    have hjs' := mem_Icc.mp hjs
    have hlo : p < x+j := by omega
    have hhi : x+j ≤ p+G := by omega
    refine mem_image.mpr ⟨(x+j,j),mem_product.mpr ⟨?_,hjs⟩,by simp⟩
    by_contra hn
    rw [mem_union] at hn
    have ok : F.Legal a k (x+j) := by
      refine ⟨fun i hi he => ?_,fun he => ?_,htrial⟩
      · have hmem : i ∈ F.active a k p :=
          mem_filter.mpr ⟨mem_range.mpr hi,he.symm ▸ hlo⟩
        exact hn (.inl (mem_image.mpr ⟨i,hmem,he⟩))
      · exact hn (.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,he⟩))
    have hle := h.least k (x+j) (by simpa [hk,p] using hlo) ok
    rw [hk] at hle
    unfold p G at *
    omega
  have hcount := (card_le_card cover).trans card_image_le
  rw [card_product] at hcount
  have hf : (shifts.card : ℤ) = F.unitWidth := by
    unfold shifts unitWidth
    rw [Int.card_Icc]
    unfold T at *
    omega
  have hc : G-2*T ≤ (centers.card : ℤ) := by
    unfold centers
    rw [Int.card_Ioc]
    omega
  have hmul : (centers.card : ℤ) ≤ ((old ∪ fixed).card : ℤ) * shifts.card := by
    exact_mod_cast hcount
  rw [hf] at hmul
  have hh := hmul.trans (mul_le_mul_of_nonneg_right htotal hw.le)
  have he : G = 2*F.unitWidth*(F.cost*F.unitThreshold+5) := rfl
  have hw' : F.unitWidth = 2*T+1 := rfl
  rw [he] at hc
  linarith

theorem unit_bound (h : F.Run a) (hs : F.slope = 1) (hr : F.Escapes a) (n : ℕ) :
    a (n+1)-a n ≤ F.unitGap := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n+1 < F.d
    · rw [h.init _ hn,h.init _ (by omega)]
      have := F.unitGap_pos
      omega
    exact unit_next h hs hr (show n+1-F.d+F.d = n+1 by omega) ih

/-- A partial resolution of Conjecture 1.20. No assertion is made for
a general slope-one vector outside these two classes. -/
theorem unit_periodic (h : F.Run a) (hs : F.slope = 1)
    (hc : F.ResidueCondition ∨ F.PrefixNonpositive) :
    (∀ n, a (n+1)-a n ≤ F.unitGap) ∧ PeriodicGaps a := by
  have escape' := hc.elim (escapes_of_residue h hs) (escapes_of_prefix h hs)
  have gaps := unit_bound h hs escape'
  exact ⟨gaps,eventually_periodic_of_bounded h hs gaps⟩

end Greedy.Form
