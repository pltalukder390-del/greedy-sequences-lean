module

public import FollowUp.RaysSwing

/-!
# A common growth order for the shortest and the uniform covering length
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

def depth (m : ℕ) : ℕ :=
  Nat.find (show ∃ t : ℕ, 2^m*2^t≤3^t from ⟨2*m,sufficient m⟩)

def required (L m : ℕ) : ℕ := (10*L)^depth m
theorem exists_loss (L : ℕ) : ∃ b : ℕ, 2*variation L*(2:ℤ)^b≤3^b := by
  let u := 4*(variation L).toNat
  refine ⟨u,?_⟩
  have t := Drift.spread (by decide : (0:ℤ)<2) (by decide : (2:ℤ)<3) u
  have v : 4*variation L≤(2:ℤ)+u := by unfold u; omega
  have w := mul_le_mul_of_nonneg_right v (show 0≤(2:ℤ)^u by positivity)
  linarith only [t,w]

def loss (L : ℕ) : ℕ := Nat.find (exists_loss L)

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}
variable {N W : ℕ}

theorem depth_spec (m : ℕ) : 2^m*2^depth m≤3^depth m :=
  Nat.find_spec (show ∃ t : ℕ, 2^m*2^t≤3^t from ⟨2*m,sufficient m⟩)

theorem min_depth (p : 2^m*2^t≤3^t) : depth m≤t :=
  Nat.find_min' (show ∃ t : ℕ, 2^m*2^t≤3^t from ⟨2*m,sufficient m⟩) p

theorem least_scale (h : 5≤L) (wp : 0<W) :
    ∃ k : ℕ, W≤(10*L)^k ∧ (10*L)^k≤10*L*W := by
  have ex : ∃ k : ℕ, W≤(10*L)^k :=
    ⟨W,(Nat.lt_two_pow_self (n:=W)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases q : Nat.find ex with
  | zero =>
    rw [pow_zero]
    exact Nat.mul_pos (by omega) wp
  | succ k =>
    have := Nat.find_min ex (show k<Nat.find ex by omega)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (by omega)

theorem absorb (L : ℕ) : 2*variation L*(2:ℤ)^loss L≤3^loss L :=
  Nat.find_spec (exists_loss L)

theorem compare_depth (p : (2:ℤ)^t*2^m≤3^t*variation L) :
    depth (m+1)≤t+loss L := by
  have u := mul_le_mul_of_nonneg_right p (show 0≤2*(2:ℤ)^loss L by positivity)
  have v := mul_le_mul_of_nonneg_left (absorb L) (show 0≤(3:ℤ)^t by positivity)
  have z : (2:ℤ)^(m+1)*2^(t+loss L)≤3^(t+loss L) := by
    rw [pow_add,pow_add 2 t,pow_add 3 t]
    norm_num
    linarith only [u,v]
  apply min_depth
  exact_mod_cast z

variable (r : Run (P L h) Q a)
include r

theorem uniform_cover (m N : ℕ) : Covers L a N (11*(10*L)^2*required L m) m := by
  rw [required,show 11*(10*L)^2*(10*L)^depth m=11*(10*L)^(depth m+2) by rw [pow_add];ring]
  exact upper r N (depth_spec m)

theorem no_short_cover (p : Covers L a N W m) :
    required L m≤(10*L)^(loss L+1)*W := by
  have wp : 0<W := by
    obtain ⟨n,l,u,_⟩ := covers_residues r p 0
    omega
  obtain ⟨k,f,g⟩ := least_scale h wp
  have b : depth m≤k+loss L := by
    cases m with
    | zero =>
      have := min_depth (sufficient 0)
      omega
    | succ m => exact compare_depth (lower r p f)
  unfold required
  calc
    _ ≤ (10*L)^(k+loss L) := Nat.pow_le_pow_right (by omega) b
    _ = (10*L)^loss L*(10*L)^k := by rw [Nat.add_comm k,pow_add]
    _ ≤ (10*L)^loss L*(10*L*W) := Nat.mul_le_mul_left _ g
    _ = (10*L)^(loss L+1)*W := by rw [pow_succ]; ring

end Greedy.Switch.Rays
