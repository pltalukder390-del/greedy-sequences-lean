module

public import FollowUp.HarmonicDip

/-!
# Upper logarithmic density and lower natural density
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

noncomputable section
open Filter

def logarithmic (a : Stream) (n : ℕ) := mass a 1 n / Real.log n
def ordinary (a : Stream) (n : ℕ) := (count a n:ℝ) / n
def coefficient : ℝ := 6146501964/10000000000

theorem tends : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

variable {a : Stream} {r : ℝ}

theorem eventual_log (cert : Table.Valid) (hf : a.Free) (hr : coefficient < r) :
    ∀ᶠ n in atTop, logarithmic a n < r := by
  have p : 0 < 10000000000*r-6146501964 := by unfold coefficient at hr; linarith
  filter_upwards [eventually_ge_atTop (1:ℕ),tends.eventually (eventually_gt_atTop 0),
    tends.eventually (eventually_gt_atTop (566885612206/(10000000000*r-6146501964)))]
    with n hn pos big
  apply (div_lt_iff₀ pos).mpr
  have u := uniform_bound cert hf (by decide : 0 < 1) hn
  rw [Nat.cast_one,div_one] at u
  have l := (div_lt_iff₀ p).mp big
  linarith only [l,u]

theorem recurrent (cert : Table.Valid) (hf : a.Free) (hr : coefficient < r) :
    ∃ᶠ n in atTop, ordinary a n < r := by
  have p : 0 < 10000000000*r-6146501964 := by unfold coefficient at hr; linarith
  rw [frequently_atTop]
  intro X
  let Y := X+1
  have small : 0 < Y := Nat.succ_pos _
  obtain ⟨N,hN,q⟩ := ((eventually_ge_atTop Y).and
    (tends.eventually (eventually_gt_atTop
      ((10000000000*r+576885612206)/(10000000000*r-6146501964)+Real.log Y)))).exists
  have g := (div_lt_iff₀ p).mp (lt_sub_iff_add_lt.mpr q)
  rw [mul_comm (Real.log (N:ℝ) - Real.log Y)] at g
  obtain ⟨n,hn,v⟩ := low_prefix cert hf (by linarith : 0 ≤ r) small hN g
  have hx := (mem_Ico.mp hn).1
  exact ⟨n,(Nat.le_succ _).trans hx,(div_lt_iff₀ (by exact_mod_cast small.trans_le hx)).mpr v⟩

theorem upper_log (cert : Table.Valid) (hf : a.Free) :
    limsup (logarithmic a) atTop ≤ coefficient := by
  have b : IsCoboundedUnder (· ≤ ·) atTop (logarithmic a) := by
    apply isCoboundedUnder_le_of_eventually_le atTop (x := 0)
    filter_upwards [tends.eventually (eventually_gt_atTop 0)] with n h
    apply div_nonneg _ h.le
    exact sum_nonneg (fun i _ => by positivity)
  by_contra! h
  obtain ⟨r,hr,lt⟩ := exists_between h
  exact lt.not_ge (limsup_le_of_le b ((eventual_log cert hf hr).mono fun _ e => e.le))

theorem lower_natural (cert : Table.Valid) (hf : a.Free) :
    liminf (ordinary a) atTop ≤ coefficient := by
  have b : IsBoundedUnder (· ≥ ·) atTop (ordinary a) :=
    ⟨0,show ∀ᶠ n in atTop, 0 ≤ ordinary a n from
      Eventually.of_forall (fun _ => by unfold ordinary; positivity)⟩
  by_contra! h
  obtain ⟨r,hr,lt⟩ := exists_between h
  exact lt.not_ge (liminf_le_of_frequently_le ((recurrent cert hf hr).mono fun _ e => e.le) b)

theorem numerical_gain : 6165015635/10000000000 - coefficient = 18513671/10000000000 := by
  norm_num [coefficient]

end

end Greedy.Harmonic
