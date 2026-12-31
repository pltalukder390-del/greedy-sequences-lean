module

public import FollowUp.WideSeparation

/-!
# A common lower bound on disagreement with eventually repeating words
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

open Local

/-- Two phases that are visibly different after every common dilation.
The starting positions are congruent modulo 26. -/
def Twins (f : ℕ → Bool) := ∀ k : ℕ,
  (∀ i<2^k, f (11617*2^k+i)=pattern (3*2^k+i)) ∧
  (∀ i<2^k, f (16791*2^k+i)=pattern (6*2^k+i))

def EventuallyRepeats (g : ℕ → Bool) (T p : ℕ) :=
  ∀ i≥T, g (i+p)=g i

def Far (f : ℕ → Bool) :=
  ∀ (g : ℕ → Bool) (T p : ℕ), 0<p → EventuallyRepeats g T p →
    ∃ N, ∀ n≥N, n≤100000*total (mismatch f g) 0 n

namespace Twins
variable {f g : ℕ → Bool} {T p k : ℕ}

theorem iterate (e : EventuallyRepeats g T p) {i : ℕ} (l : T≤i) (j : ℕ) :
    g (i+p*j)=g i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,←add_assoc,e _ (by omega),ih]

theorem align (b : 0<p) (e : EventuallyRepeats g T p) {m : ℕ} (h : T≤m) :
    ∃ z≤p, ∀ i, g (11617*m+i)=g (16791*m+26*z+i) := by
  let q := 199*m
  let z := p-q%p
  have eq : q+z=p*(q/p+1) := by
    have := Nat.div_add_mod q p
    have := Nat.mod_lt q b
    rw [Nat.mul_succ]
    unfold z
    omega
  refine ⟨z,Nat.sub_le ..,fun i => ?_⟩
  have v := iterate e (i:=11617*m+i) (by omega) (26*(q/p+1))
  rw [mul_left_comm p 26,←eq] at v
  unfold q at v
  symm
  rwa [show 11617*m+i+26*(199*m+z)=16791*m+26*z+i by ring] at v

theorem large (u : Twins f) (b : 0<p) (e : EventuallyRepeats g T p)
    (h : T+1000*(p+1)≤2^k) {n : ℕ} (l : 16792*2^k≤n) :
    10*(2^k/28)≤total (mismatch f g) 0 n := by
  let m := 2^k
  have t : T+1000*(p+1)≤m := h
  obtain ⟨z,pz,gg⟩ := align b e (show T≤m by omega)
  have q (i : ℕ) (s : i<26*(m/28)) :
      f (16791*m+26*z+i)=pattern (3*m+(3*m+i)) := by
    rw [add_assoc,(u k).2 (26*z+i) (by change 26*z+i<m; omega)]
    unfold pattern
    change Nat.testBit _ ((6*m+(26*z+i))%26)=Nat.testBit _ _
    rw [show (6*m+(26*z+i))%26=(3*m+(3*m+i))%26 by omega]
  have w := force (l:=26*(m/28)) (t:=3*m) (r:=3*m)
    (u:=11617*m) (g:=g) (fun i a => (u k).1 _ (show i<m by omega)) q (fun i _ => gg i)
  rw [rounds (cycle_compare _)] at w
  have first := Nat.mul_le_mul_right (m/28) (separated _ (times_three k))
  exact (first.trans w).trans (disjoint _ (by omega) (by change 16792*m≤n at l; omega))

theorem far (u : Twins f) : Far f := by
  intro g T p b e
  refine ⟨33584*(T+1000*(p+1)),fun n hn => ?_⟩
  obtain ⟨k,l,r⟩ := Patches.scale (n:=n) (by decide : 0<16792) (by omega)
  rw [←mul_assoc] at r
  have w : T+1000*(p+1)≤2^k := Nat.le_of_mul_le_mul_left (hn.trans r.le) (by decide)
  have q := u.large b e w l
  omega

end Twins

end Greedy.DyadicPair
