module

public import FollowUp.RaysLimit

/-!
# A uniform oscillation from below on every real unit interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

open Filter Topology

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}
variable {x y : ℝ}

theorem embed_grid (h : 5≤L) (p : 0≤x)
    (l : ⌈(↑(10*L:ℕ):ℝ)^k*x⌉₊≤n)
    (u : n<⌈(↑(10*L:ℕ):ℝ)^k*x⌉₊+(10*L)^k) :
    ∃ y : ℝ, x≤y ∧ y≤x+1 ∧ index L k y=n := by
  let b := (↑(10*L:ℕ):ℝ)^k
  have hl : 0<10*L := by omega
  have q : 0<b := by unfold b; positivity
  have v := Nat.ceil_lt_add_one (show 0≤b*x by positivity)
  have f : (n:ℝ)+1≤↑(⌈b*x⌉₊:ℕ)+b := by
    have f' : n+1≤⌈b*x⌉₊+(10*L)^k := u
    unfold b at *
    exact_mod_cast f'
  refine ⟨n/b,(le_div_iff₀ q).mpr ?_,(div_le_iff₀ q).mpr ?_,?_⟩
  · rw [mul_comm]
    exact Nat.ceil_le.mp l
  · linarith only [v,f]
  change ⌊b*((n:ℝ)/b)⌋₊=n
  rw [mul_div_cancel₀ _ q.ne',Nat.floor_natCast]

theorem fitting (h : 5≤L) (t : ℕ) : 11*(10*L)^(t+2)≤(10*L)^(t+3) := by
  rw [show t+3=t+2+1 by omega,pow_succ' (10*L) (t+2)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem normalized_gap {i j : ℤ} (g : 45*(3:ℤ)^t≤2^t*(i-j)) :
    (40:ℝ)/3≤(2/3:ℝ)^(t+3)*i-(2/3:ℝ)^(t+3)*j := by
  have f : 45*(3:ℝ)^t≤2^t*((i:ℝ)-j) := by exact_mod_cast g
  have w : (45:ℝ)≤(2/3:ℝ)^t*((i:ℝ)-j) := by
    rw [div_pow,div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr f
  rw [pow_add]
  linarith only [w]

variable (r : Run (P L h) Q a)
include r

theorem unit_lower (p : 0≤x) :
    ∃ y z : ℝ, x≤y ∧ y≤x+1 ∧ x≤z ∧ z≤x+1 ∧ 13≤profile L a y-profile L a z := by
  obtain ⟨t,b⟩ := ratio_small (budget L) (show (0:ℝ)<1/2 by norm_num)
  let k := t+3
  let N := ⌈(↑(10*L:ℕ):ℝ)^k*x⌉₊
  obtain ⟨i,j,xi,yi,xj,yj,w⟩ := window_lower r N t
  have f : N+11*(10*L)^(t+2)≤N+(10*L)^k := Nat.add_le_add_left (fitting h t) _
  obtain ⟨y,ly,uy,iy⟩ := embed_grid h p xi (lt_of_lt_of_le yi f)
  obtain ⟨z,lz,uz,iz⟩ := embed_grid h p xj (lt_of_lt_of_le yj f)
  have v : (40:ℝ)/3≤sample L a y k-sample L a z k := by
    rw [sample,sample,iy,iz]
    exact normalized_gap w
  have ey := (abs_le.mp (uniform_error r (p.trans ly) k)).1
  have ez := (abs_le.mp (uniform_error r (p.trans lz) k)).2
  have s : (2/3:ℝ)^k*budget L<1/6 := by
    unfold k; rw [pow_add]; linarith only [b]
  exact ⟨y,z,ly,uy,lz,uz,by linarith only [v,ey,ez,s]⟩

end Greedy.Switch.Rays
