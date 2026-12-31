module

public import FollowUp.MixedScale
public import FollowUp.MixedExist

/-!
# Positive prefix mass and trial collisions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

def mass (Q : Form) := ∑ j ∈ range (Q.d-1), max (pref Q j) 0

def fixed (Q : Form) (a : ℕ → ℤ) (n : ℕ) :=
  (Ioo (a n) (a (n+1))).filter fun x =>
    Q.d≤n+1 ∧ Q.trial a (n+1-Q.d) x=x

variable {F Q : Form} {a : ℕ → ℤ} {w n m k : ℕ} {G H p : ℤ}

theorem fixed_card (r : Run F Q a) (n : ℕ) :
    (fixed Q a n).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨_,h,u⟩ := mem_filter.mp hx
  have ok := ((r.accepts (n+1) (by omega)).2 (n+1-Q.d) (by omega)).2.1
  exact Form.fixed_unique ok u (mem_filter.mp hy).2.2

theorem no_fixed {x : ℤ} (left : a n<x) (right : x<a (n+1))
    (eq : k+Q.d=n+1) (free : x ∉ fixed Q a n) : Q.trial a k x≠x := by
  intro u
  exact free (mem_filter.mpr ⟨mem_Ioo.mpr ⟨left,right⟩,by omega,by
    rwa [show n+1-Q.d=k by omega]⟩)

theorem mass_nonneg (Q : Form) : 0≤mass Q :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem load_bound (inc : StrictMono a) (eq : k+Q.d=n+1)
    (past : ∀ j<n, diff a j≤G) :
    loadSum Q a k (Q.d-1) ≤ mass Q*G := by
  rw [mass,sum_mul]
  refine sum_le_sum ?_
  intro j hj
  have lt := mem_range.mp hj
  exact mul_le_mul (le_max_left _ _) (past (k+j) (by omega))
    (sub_nonneg.mpr (inc.monotone (by omega))) (le_max_right _ _)

theorem threshold (room : Room F w) (r : Run F Q a)
    (unit : Q.slope=1) (wide : 0<Q.d) (z : 0<Q.last)
    (hp : 0<p) (low : ∀ j<Q.d, -p≤pref Q j)
    (cap : p^m * (p*(Q.d*G)) < (p+1)^m*H) (hh : 0<H)
    (space : H+↑(w*(Q.d*m+2))≤G+1)
    (test : mass Q*G<Q.last*H) (n : ℕ) :
    diff a n≤G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨x,l,u,ok,fresh,clear⟩ :=
      free_mark (B:=Q.d*m+2) room r unit hp low ih cap hh (fixed Q a n)
        (by have := fixed_card r n; omega)
    by_contra! gap
    unfold diff at gap
    have above : a n<x := by omega
    have below : x<a (n+1) := by omega
    refine below.not_ge (r.least _ _ above ok ?_)
    intro k eq
    refine ⟨fun j hj => fresh _ (by omega),no_fixed above below eq clear,?_⟩
    intro j hj
    have lift := mul_le_mul_of_nonneg_left (show H≤x-a n by omega) z.le
    have early := r.inc.monotone (show j≤n by omega)
    have bound := load_bound r.inc eq ih
    rw [trial unit wide eq]
    omega

/-- A positive threshold for the signed rule is enough even if some
prefix sums are positive. No constraint is placed on the other signs. -/
theorem mass_bound (room : Room F w) (r : Run F Q a)
    (unit : Q.slope=1) (wide : 0<Q.d) (lt : mass Q<Q.last)
    {b P : ℕ} (hp : 0<P) (low : ∀ j<Q.d, -(P:ℤ)≤pref Q j)
    (hb : 2*P*Q.d<2^b) (hw : 0<w) (n : ℕ) :
    diff a n≤2*Q.last*↑(w*(Q.d*(P*b)+2)) := by
  let s := (↑(w*(Q.d*(P*b)+2)):ℤ)
  have hs : 0<s := by unfold s; positivity
  have hz : 0<Q.last := (mass_nonneg Q).trans_lt lt
  let H := (2*Q.last-1)*s
  have hh : 0<H := mul_pos (by omega) hs
  have roomSize : 2*Q.last*s ≤ 2*H := by
    unfold H
    have := mul_le_mul_of_nonneg_right (show 2*Q.last≤2*(2*Q.last-1) by omega) hs.le
    linarith
  refine threshold room r unit wide hz (by omega : 0<(P:ℤ)) low
    (admissible hp hb hh roomSize) hh ?_ ?_ n
  · change H+s≤2*Q.last*s+1
    unfold H
    linarith
  have slack : 2*mass Q<2*Q.last-1 := by omega
  have t := mul_lt_mul_of_pos_left slack (mul_pos hz hs)
  change mass Q*(2*Q.last*s)<Q.last*H
  unfold H
  linarith

theorem mixed_log (fp : Positive F) (unit : Q.slope=1) (wide : 0<Q.d)
    (lt : mass Q<Q.last) (start : Q.c 0≠0)
    {P b : ℕ} (hp : 0<P) (low : ∀ j<Q.d, -(P:ℤ)≤pref Q j)
    (hb : 2*P*Q.d<2^b) :
    (∃! a, Run F Q a) ∧ ∀ a, Run F Q a → ∀ n,
      diff a n≤2*Q.last*↑(2*(Q.d*(P*b)+2)) := by
  refine ⟨?_,fun _ r => mass_bound (positive_room fp) r unit wide lt hp low hb (by decide)⟩
  by_cases nz : Q.last=1
  · have nonpos (j : ℕ) (hj : j<Q.d) : pref Q j≤0 := by
      rcases lt_or_eq_of_le (show j≤Q.d-1 by omega) with l|e
      · have h : max (pref Q j) 0≤mass Q :=
          single_le_sum (f:=fun k => max (pref Q k) 0)
            (fun _ _ => le_max_right _ _) (mem_range.mpr l)
        omega
      have eq : j+1=Q.d := by omega
      rw [pref,eq]
      unfold Form.slope at unit
      omega
    have neg := nonpos 0 wide
    rw [pref,show (0:ℕ)+1=1 by rfl,sum_range_one] at neg
    have out : Outward Q := ⟨wide,unit,by omega,nonpos⟩
    have run := exists_run (F:=F) ⟨fp.wide,fun _ h _ _ b => fp.above h _ b⟩ out
    exact ⟨_,run,fun _ r => r.unique run⟩
  exact unique_survival (positive_room fp) nz

end Greedy.Mixed
