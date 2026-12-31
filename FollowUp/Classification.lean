module

public import FollowUp.Obstruction

/-!
# Classification of the redundant equal pairs

The positive integer m preserves the omitted integers for (t,t) iff
stripping all factors 2t leaves either 1 or an odd number not coprime
to t. No other positive equal pair can be redundant.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Dilations
open Spectral Several

variable {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ} {m : ℕ}

theorem scaled_iff (h : (pair t ht).Run a) (e : ℕ) :
    Stable a (radix t^e*m) ↔ Stable a m := by
  induction e with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_assoc,scale_iff h,ih]

/-- Apply a preserving odd dilation to the seed centered at b^e*w,
then divide the new center by b^e. -/
theorem affine_image (h : (pair t ht).Run a) (st : Stable a m)
    {e : ℕ} (he : 0 < e) {D : ℤ} (hD : 0 < D)
    (eq : (m:ℤ) = 1+2*(radix t:ℤ)^e*D)
    {w : ℤ} (hw : 0 < w) (hit : Occurs a w) : Occurs a ((m:ℤ)*w+D) := by
  let b := (radix t:ℤ)
  have hb : 4 ≤ b := by unfold b; have := base_lb ht; omega
  have bt : b = 2*t := by simp [b,radix]
  let x := b^e*w
  have pos : 0 < x := by unfold x; positivity
  have near : Occurs a (x+1) := by
    obtain ⟨i,hi⟩ : ∃ i, e = i+1 := ⟨e-1,by omega⟩
    unfold x
    rw [hi,pow_succ',mul_assoc]
    exact after_block h (k := b^i*w) (by positivity)
  have miss : ¬ Occurs a (b*x+t) :=
    (middle h pos.le).mpr ⟨(scale_pow h e hw.le).mpr hit,near⟩
  have out := st _ (by positivity) miss
  have zpos : 0 < (m:ℤ)*w+D := by positivity
  have shape : (m:ℤ)*(b*x+t) = b*(b^e*((m:ℤ)*w+D))+t := by
    change (m:ℤ) = 1+2*b^e*D at eq
    unfold x
    rw [eq]
    have aux : 2*b^e*D*t = b*b^e*D := by rw [bt]; ring
    linarith
  rw [shape] at out
  exact (scale_pow h e zpos.le).mp
    (((middle h (x := b^e*((m:ℤ)*w+D)) (by positivity)).mp out).1)

theorem no_coprime (h : (pair t ht).Run a) (hm : 1 < m) (odd : m%2 = 1)
    (co : m.Coprime t) : ¬ Stable a m := by
  intro st
  obtain ⟨j,k,hk,ret⟩ := radix_return ht hm odd co
  have hb := base_lb ht
  obtain ⟨e,d,hd,nd,fac⟩ := remove_base (b := radix t) (n := radix t^3*k)
    (by omega) (by positivity)
  have he : 0 < e := by
    by_contra bad
    rw [show e = 0 by omega,pow_zero,one_mul] at fac
    exact nd ⟨radix t^2*k,by rw [← fac]; ring⟩
  have eq : ((m^j:ℕ):ℤ) = 1+2*(radix t:ℤ)^e*d := by
    rw [ret,mul_assoc 2,fac]
    push_cast
    ring
  have eq' : ((m^j:ℕ):ℤ) = 1+(radix t:ℤ)^3*(2*k) := by
    rw [ret]
    push_cast
    ring
  obtain ⟨w,hw,hit,miss⟩ := affine_obstruction h (D := d) (by positivity)
    (by omega) (fun dv => nd (Int.natCast_dvd_natCast.mp dv)) eq'
  exact miss (affine_image h (st.pow (by omega) j) he (by omega) eq hw hit)

/-- An even multiplier that preserves holes is divisible by the entire
radix. We test just the seed t(2t+1). -/
theorem even_case (h : (pair t ht).Run a) (hm : 0 < m)
    (even : m%2 = 0) (st : Stable a m) : radix t ∣ m := by
  have tpos : (0:ℤ) < t := by omega
  have yes : Occurs a t := by
    by_contra no
    have out := (middle h (x := 0) le_rfl).mp (by simpa using no)
    obtain ⟨i,hi⟩ := out.1
    have := h.pos i
    omega
  have next : Occurs a ((t:ℤ)+1) := by
    apply selected h (by omega)
    intro d
    have q : (t:ℤ) ∣ 1 := (Int.dvd_add_right (dvd_refl _)).mp d
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) q
    omega
  have miss := (middle h tpos.le).mpr ⟨yes,next⟩
  have out := st _ (by positivity) miss
  let k := m/2
  have pos : (0:ℤ) < k := by unfold k; omega
  have mk : (m:ℤ) = 2*k := by unfold k; omega
  have eq : (m:ℤ)*((radix t:ℤ)*t+t) = (radix t:ℤ)*(k*(2*(t:ℤ)+1)) := by
    rw [mk]
    simp only [radix,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [eq,scale h (by positivity)] at out
  have mult := multiple h (by positivity) out
  have div : (t:ℤ) ∣ k := by
    have q := dvd_sub mult (show (t:ℤ) ∣ k*2*t from dvd_mul_left _ _)
    rwa [show (k:ℤ)*(2*t+1)-k*2*t = k by ring] at q
  rw [show m = 2*k by omega]
  exact Nat.mul_dvd_mul (dvd_refl 2) (Int.natCast_dvd_natCast.mp div)

def Admissible (t m : ℕ) : Prop :=
  ∃ e d : ℕ, m = radix t^e*d ∧ (d = 1 ∨ (d%2 = 1 ∧ ¬ d.Coprime t))

theorem stable_iff (h : (pair t ht).Run a) (hm : 0 < m) :
    Stable a m ↔ Admissible t m := by
  constructor
  · intro st
    have hb := base_lb ht
    obtain ⟨e,d,hd,nd,rfl⟩ := remove_base (b := radix t) (by omega) hm
    have core := (scaled_iff h e).mp st
    refine ⟨e,d,rfl,?_⟩
    by_cases one : d = 1
    · exact Or.inl one
    have odd : d%2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one d with even|odd
      · exact (nd (even_case h hd even core)).elim
      exact odd
    exact Or.inr ⟨odd, fun co => no_coprime h (by omega) odd co core⟩
  rintro ⟨e,d,rfl,hd⟩
  apply (scaled_iff h e).mpr
  rcases hd with rfl|⟨odd,co⟩
  · exact Stable.one a
  exact odd_common h odd co

theorem first_three (h : (pair t ht).Run a) :
    a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 := by
  have small (x : ℤ) (lo : 0 < x) (hi : x ≤ 3) : Occurs a x := by
    by_contra bad
    obtain ⟨i,e⟩ := (hole h lo).mp bad
    have p := h.pos i
    have q := h.inc (show i < i+1 by omega)
    have low := mul_le_mul (show (2:ℤ) ≤ t by omega)
      (show 3 ≤ a i + a (i+1) by omega) (by decide : (0:ℤ) ≤ 3) (by omega)
    omega
  obtain ⟨i,hi⟩ := small 2 (by decide) (by decide)
  obtain ⟨j,hj⟩ := small 3 (by decide) (by decide)
  have z := first h
  have il : 0 < i := h.inc.lt_iff_lt.mp (by omega)
  have jl : i < j := h.inc.lt_iff_lt.mp (by omega)
  have up := h.growth j
  rw [show i = 1 by omega] at hi
  rw [show j = 2 by omega] at hj
  exact ⟨z,hi,hj⟩

theorem divides_weight (h : (pair t ht).Run a) {u : ℕ} {hu : 2 ≤ u}
    (run : Several.Run (pair t ht) (pair u hu) a) : t ∣ u := by
  obtain ⟨e₀,e₁,e₂⟩ := first_three h
  have out := (extra_iff h hu).mp run
  have d₁ := out 0
  have d₂ := out 1
  rw [show 0+1 = 1 by decide,e₀,e₁] at d₁
  rw [show 1+1 = 2 by decide,e₁,e₂] at d₂
  have a₁ := multiple h (by positivity) d₁
  have a₂ := multiple h (by positivity) d₂
  have d := dvd_sub (dvd_mul_of_dvd_left a₁ 2) a₂
  rw [show (u:ℤ)*(1+2)*2-u*(2+3) = u by ring] at d
  exact Int.natCast_dvd_natCast.mp d

/-- Complete test for adding an arbitrary equal pair (u,u), u ≥ 2. -/
theorem redundant_iff (h : (pair t ht).Run a) {u : ℕ} (hu : 2 ≤ u) :
    Several.Run (pair t ht) (pair u hu) a ↔
      ∃ m : ℕ, u = t*m ∧ Admissible t m := by
  constructor
  · intro run
    obtain ⟨m,rfl⟩ := divides_weight h run
    have hm : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < t*m)
    exact ⟨m,rfl,(stable_iff h hm).mp ((joint_iff h hu).mp run)⟩
  rintro ⟨m,rfl,good⟩
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < t*m)
  exact (joint_iff h hu).mpr ((stable_iff h hm).mpr good)

end Greedy.Dilations
