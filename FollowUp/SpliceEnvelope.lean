module

public import FollowUp.SpliceSuffix

/-!
# Upper control and exponential precision at the first crossing
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter

/-- Both the upper function and the margin below one third of the optimum increase weakly. -/
structure Envelope (W : ℕ → ℝ) : Prop where
  grows : Tendsto W atTop atTop
  mono : Monotone W
  space : Monotone (fun n => peak n - 3 * W n)
  below : ∀ n, 3 * W n ≤ peak n

def Guard (W : ℕ → ℝ) (P D : Finset ℕ) (t : ℕ) : Prop :=
  ∀ j, Icc 1 j ∩ D ⊆ P ∨ part D j + t ≤ W j

def Precision (N : ℕ) (y r h : ℝ) : Prop :=
  y ≤ h ∧ h < y + Real.exp (-(3*y)) ∧ h < y + Real.exp (r - peak N)

variable {W : ℕ → ℝ} {P B C D : Finset ℕ} {d N j x t : ℕ} {z r : ℝ}

theorem suffix_account (ctrl : CeilingCost P (slice (best N) d (N/4)) C)
    (head : peak N-3*z-5 ≤ part (best N) d) (new : ¬ Icc 1 j ∩ C ⊆ P) :
    3 * part C j + peak N ≤ peak j + 3*z + 3 * recSum P + 11 := by
  obtain ⟨a,ha⟩ := ctrl.starts j new
  have h := mem_Icc.mp (mem_inter.mp ha).1
  have q := mem_Icc.mp (mem_inter.mp (mem_inter.mp ha).2).1
  have l : d ≤ j := by omega
  have u := (slice_bound (best N) d (N/4) j l).trans (best_part N j)
  linarith only [u,head,ctrl.bound j]

theorem prefix_account (ctrl : CeilingCost P (slice (best N) d (N/4)) C)
    (head : peak N-3*z-5 ≤ part (best N) d) (s : D ⊆ C)
    (new : ¬ Icc 1 j ∩ D ⊆ P) :
    3 * part D j + peak N ≤ peak j + 3*z + 3 * recSum P + 11 := by
  have bad : ¬ Icc 1 j ∩ C ⊆ P :=
    fun h => new ((inter_subset_inter (Subset.refl _) s).trans h)
  linarith only [suffix_account ctrl head bad,part_mono s j]

theorem sharp_jump (ctrl : CeilingCost P (slice (best N) d (N/4)) C)
    (head : peak N-3*z-5 ≤ part (best N) d) (s : D ⊆ C)
    (cap : D ⊆ Icc 1 x) (hx : x ∈ D)
    (lo : recSum P+1 ≤ z) (hi : 3 * recSum P+12 ≤ peak N - 3*z)
    (room : 3 * recSum P + 12 ≤ r)
    (m : z ≤ recSum D) (b : recSum D < z + 1/(x:ℝ)) :
    Precision N z r (recSum D) := by
  have p : (0:ℝ) < x := by exact_mod_cast (mem_Icc.mp (cap hx)).1
  have e : Icc 1 x ∩ D = D := inter_eq_right.mpr cap
  have bad : ¬ Icc 1 x ∩ D ⊆ P := by
    rw [e]
    intro sub
    linarith only [m,lo,recSum_mono sub]
  have h := prefix_account ctrl head s bad
  rw [part,e] at h
  have inc : peak x ≤ 1 + Real.log x :=
    (recSum_mono (best_spec x).1).trans (harmonic_log x)
  have a : Real.log (1/(x:ℝ)) ≤ 3*recSum P+12 - peak N := by
    rw [Real.log_div one_ne_zero p.ne',Real.log_one]
    linarith only [inc,m,h]
  have u := (Real.log_le_iff_le_exp (by positivity)).mp a
  have v := b.trans_le (add_le_add_right u z)
  refine ⟨m,v.trans_le (add_le_add_right (Real.exp_le_exp.mpr ?_) _),
    v.trans_le (add_le_add_right (Real.exp_le_exp.mpr ?_) _)⟩
  · linarith only [hi]
  · linarith only [room]

theorem precision_one (p : Precision N z r (recSum D)) (hz : 0 ≤ z) :
    recSum D < z+1 := by
  have h : Real.exp (-(3*z)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hz])
  exact p.2.1.trans_le (add_le_add_right h _)

theorem guard_step {E : Finset ℕ} (w : Envelope W)
    (ctrl : CeilingCost P (slice (best N) d (N/4)) C)
    (head : peak N-3*z-5 ≤ part (best N) d) (s : D ⊆ C)
    (lock : Icc 1 N ∩ E = Icc 1 N ∩ D)
    (cost : recSum E ≤ recSum D+1) (mass : recSum D < z+1)
    (gap : recSum P+t+4 ≤ W N - z) : Guard W P E t := by
  intro j
  rcases le_or_gt j N with l|l
  · have h : Icc 1 j ∩ E = Icc 1 j ∩ D := by
      have e : Icc 1 j ∩ Icc 1 N = Icc 1 j := inter_eq_left.mpr (Icc_subset_Icc le_rfl l)
      rw [← e,inter_assoc,lock,← inter_assoc,e]
    rw [part,h]
    by_cases sub : Icc 1 j ∩ D ⊆ P
    · exact Or.inl sub
    right
    change part D j + t ≤ W j
    have v : peak j - 3*W j ≤ peak N - 3*W N := w.space l
    linarith only [prefix_account ctrl head s sub,v,gap]
  · right
    linarith only [part_le E j,cost,mass,w.mono l.le,gap,recSum_nonneg P]

theorem envelope_step (w : Envelope W) (p : Seed P) (lo : recSum P+1 ≤ z)
    (gap : (total P:ℝ) + recSum P + t + 7 ≤ W N - z)
    (room : 3*recSum P + 12 ≤ r) :
    ∃ E, Seed E ∧ Extension P E ∧ recSum P+1 ≤ recSum E ∧
      Guard W P E t ∧ N < total E ∧ Precision N z r (part E N) := by
  have pt : (0:ℝ) ≤ t := by positivity
  have ps : (0:ℝ) ≤ total P := by positivity
  have pp := recSum_nonneg P
  have pw := w.below N
  have zp : 0 ≤ z := by linarith only [lo,pp]
  have budget : (total P:ℝ)+2 ≤ peak N - 3*z - 5 := by
    linarith only [pw,ps,pt,pp,gap]
  have hi : 3*recSum P + 12 ≤ peak N - 3*z := by
    linarith only [pw,ps,pt,gap]
  obtain ⟨d,small,head,heavy⟩ := select_suffix zp
    (show 0 < peak N - 3*z - 5 by linarith only [ps,budget])
  have far : total P + 2 ≤ d := by
    have q : part (best N) d ≤ d :=
      (recSum_mono inter_subset_left).trans (recSum_head d)
    exact_mod_cast budget.trans (head.trans q)
  let B := slice (best N) d (N/4)
  have big : ∀ b ∈ B, total P+1 < b := by
    intro b hb
    have := (mem_Icc.mp (mem_inter.mp hb).1).1
    omega
  have free : ConsecutiveSumFree B := clip_free (best_spec N).2 _ _
  obtain ⟨C,st,ctrl⟩ := controlled_splice p free big
  have v : Seed C := ⟨st.valid,p.positive.trans_le (total_mono st.old)⟩
  have ext : Extension P C := by
    refine ⟨st.old,?_⟩
    intro a ha l
    by_contra bad
    have := st.jump _ ha bad
    omega
  have sub : C ⊆ Icc 1 N := by
    have h : Below B (N/4+1) := fun _ hb => Nat.lt_succ_of_le (mem_Icc.mp (mem_inter.mp hb).1).2
    have high := st.cap _ (by omega) h
    intro a ha
    have := high a ha
    exact mem_Icc.mpr ⟨v.pos a ha,by omega⟩
  have m := st.saved.mass (st.reserve_nonneg p.positive)
  change 3*z ≤ recSum B at heavy
  obtain ⟨D,x,sd,ex,ss,cap,subD,hx,l,b⟩ := stop_at (z:=z) p v sub ext
    (by linarith only [lo]) (by linarith only [heavy,m,pp])
  have approx := sharp_jump ctrl head subD cap hx lo hi room l b
  obtain ⟨E,ve,h,lt,lock,cost⟩ := mark_above sd N
  have g := guard_step (t:=t) w ctrl head subD lock cost (precision_one approx zp)
    (by linarith only [gap,ps])
  refine ⟨E,ve,ex.trans h,(lo.trans l).trans (recSum_mono h.sub),g,lt,?_⟩
  rw [part,lock,inter_eq_right.mpr ss]
  exact approx

end Greedy.Splice
