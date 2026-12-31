module

public import FollowUp.EdgeSix

/-!
# Binary lags from fourteen on, separated by prefixes of the first hole
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

namespace Binary
variable {a : ℕ → ℤ} {d x y : ℕ} {σ : Type} {F : ℤ → σ}

theorem cut (h : Law 1 1 d a) (q : Observes 2 a F) (m : Hole a ((d:ℤ)+2))
    (k : ℕ) (l : 0<x) (u : x<(d+2)/2^k) : F x≠F (↑((d+2)/2^k:ℕ)) := by
  intro bad
  let t := 2^k
  have pt : 0<t := by unfold t; positivity
  have low := Nat.mod_lt (d+2) pt
  have s := Nat.div_add_mod (d+2) t
  have r := Nat.mul_lt_mul_of_pos_left u pt
  have z := q.test (by omega) (by omega) bad k (↑((d+2)%t:ℕ)) (by omega) (by exact_mod_cast low)
  have w : (2:ℤ)^k=↑t := by simp [t]
  rw [w,←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_add,←Nat.cast_add] at z
  change Occurs a _ → False at m
  have t₀ := Nat.mul_pos pt l
  have e : (↑(t*((d+2)/2^k)+(d+2)%t:ℕ):ℤ)=↑d+2 := by
    change (↑(t*((d+2)/t)+(d+2)%t:ℕ):ℤ)=_
    omega
  rw [e] at z
  change t*x < t*((d+2)/t) at r
  exact z.mpr m (h.initial (by omega) (by omega))

theorem large (h : Law 1 1 d a) (hd : 14≤d) (q : Observes 2 a F) [Fintype σ] :
    6≤Fintype.card σ := by
  let p := params h (by omega)
  have g := data h (by omega)
  have hs : p.s=2 := by change (↑(1:ℕ)+↑(1:ℕ):ℤ)=2; norm_num
  have vh : p.v=1 := by change (↑(1:ℕ):ℤ)=1; norm_num
  have hh : p.H=(d:ℤ)+2 := by
    unfold Params.H
    rw [hs,vh,one_mul,add_comm]
    rfl
  have f : Hole a ((d:ℤ)+2) := hh ▸ g.first
  have z : Hole a ((d:ℤ)+5) := by
    have l := g.first_shift (t:=0) le_rfl (by change 0≤p.s-2; omega)
    have e : p.mark (p.H-p.d+0) 1=(d:ℤ)+5 := by
      unfold Params.mark
      rw [hs,vh,hh]
      change 2*((d:ℤ)+2-d+0)+1*(d+1)=_
      ring
    rwa [e] at l
  let b := (d+2)/8
  let c := (d+2)/4
  let u := (d+2)/2
  let v := (d+5)/2
  have first (x : ℕ) (l : 0<x) (r : x<d+2) : F 0≠F x :=
    fun e => (q.out le_rfl (by omega) e).mp g.zero (h.initial (by omega) (by omega))
  have a₁ : F (↑(1:ℕ))≠F b := cut h q f 3 (by omega) (by norm_num; omega)
  have a₂ : F (↑(1:ℕ))≠F c := cut h q f 2 (by omega) (by norm_num; omega)
  have b₂ : F b≠F c := cut h q f 2 (by unfold b; omega) (by unfold b; norm_num; omega)
  have end₀ (x : ℕ) (l : 0<x) (r : x≤c) : F x≠F u ∧ F x≠F v := by
    unfold c at r
    constructor
    · exact cut h q f 1 l (by norm_num; omega)
    intro e
    have w := (q.digit (by omega) (by omega) e (i:=(d:ℤ)+5-2*v) (by unfold v; omega)
      (by unfold v; omega)).mpr (by rw [show 2*(v:ℤ)+((d:ℤ)+5-2*v)=(d:ℤ)+5 by omega]; exact z)
    exact w (h.initial (by unfold v; omega) (by unfold v; omega))
  have m := end₀ 1 (by omega) (by unfold c; omega)
  have n := end₀ b (by unfold b; omega) (by unfold b c; omega)
  have r := end₀ c (by unfold c; omega) le_rfl
  have t : F u≠F v := by
    intro e
    have i : 0≤(d:ℤ)+5-2*v := by unfold v; omega
    have j : (d:ℤ)+5-2*v<2 := by unfold v; omega
    have w := (q.digit (by omega) (by omega) e i j).mpr
      (by rw [show 2*(v:ℤ)+((d:ℤ)+5-2*v)=(d:ℤ)+5 by omega]; exact z)
    change Hole a (2*(u:ℤ)+((d:ℤ)+5-2*v)) at w
    have one : 0<2*(u:ℤ)+((d:ℤ)+5-2*v) := by unfold u v; omega
    have near := h.near one (by omega) (by unfold u v; omega) (by unfold u v; omega) w f
    unfold u v at near
    omega
  exact Edge.six (first 1 (by omega) (by omega)) (first b (by unfold b; omega) (by unfold b; omega))
    (first c (by unfold c; omega) (by unfold c; omega))
    (first u (by unfold u; omega) (by unfold u; omega))
    (first v (by unfold v; omega) (by unfold v; omega)) a₁ a₂ m.1 m.2 b₂ n.1 n.2 r.1 r.2 t

end Binary

end Greedy.Lag.Edge
