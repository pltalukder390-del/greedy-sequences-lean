module

public import FollowUp.StrideForm

/-!
# Retaining charges at multiples of the exceptional lag
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

variable {Q : Form} {s N i k l T : ℕ} {a : ℕ → ℤ}

def charges (Q : Form) (s T : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range T, fee Q s j*diff a (i-s*(j+2))

theorem extract (f : Focus Q s N) (inc : StrictMono a)
    (far : l+s*(T+1)≤i) :
    charges Q s T a i ≤ ∑ b ∈ Ico l i, residual Q a s N i b := by
  let r (j : ℕ) := i-s*(j+2)
  have v {j : ℕ} (hj : j∈range T) : s<s*(j+2) ∧ l+s*(j+2)≤i := by
    have h := mem_range.mp hj
    have t := Nat.mul_le_mul_left s (show j+2≤T+1 by omega)
    exact ⟨by simpa using Nat.mul_lt_mul_of_pos_left (show 1<j+2 by omega) f.pos,
      by omega⟩
  have inj : Set.InjOn r ↑(range T) := by
    intro b hb c hc same
    have u := (v hb).2
    have w := (v hc).2
    unfold r at same
    have := Nat.mul_left_cancel f.pos (show s*(b+2)=s*(c+2) by omega)
    omega
  have sub : (range T).image r ⊆ Ico l i := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨u,w⟩ := v hj
    rw [mem_Ico]
    unfold r
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f:=residual Q a s N i) sub
    (fun _ hb _ => cost_nonneg f inc (mem_Ico.mp hb).2)
  rw [sum_image inj] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl ?_
  intro j hj
  obtain ⟨u,w⟩ := v hj
  unfold r
  rw [residual,ite_eq_right (show i-s*(j+2)≠i-s by omega),add_zero,
    show i-(i-s*(j+2))=s*(j+2) by omega,fee]

def depth (Q : Form) (s T : ℕ) := Q.d+s*(T+1)

structure Zone (Q : Form) (a : ℕ → ℤ) (s N T l n : ℕ) (H : ℤ) : Prop where
  focus : Focus Q s N
  z : 0<Q.last
  inc : StrictMono a
  pos : 0<H
  force : ∀ i, l+depth Q s T≤i → i≤n → H+H≤diff a i →
    Q.last*diff a i+charges Q s T a i < (N:ℤ)*diff a (i-s)+Q.last*H

theorem zone {F : Form} {n w m M : ℕ} {p G H : ℤ}
    (room : Room F w) (r : Run F Q a)
    (unit : Q.slope=1) (f : Focus Q s N) (z : 0<Q.last)
    (hp : 0<p) (low : ∀ j<Q.d, -p≤pref Q j)
    (cap : p^m * (p*(Q.d*G)) < (p+1)^m*H) (hh : 0<H)
    (e : length w Q.d m M=H) (right : n≤l+M) (past : ∀ j<n, diff a j≤G) :
    Zone Q a s N T l n H := by
  refine ⟨f,z,r.inc,hh,?_⟩
  intro i h hi large
  have wide := f.pos.trans f.short
  obtain ⟨_,k,eq,ne⟩ := needed room r unit wide z hp low cap hh
    (fun j hj => past j (hj.trans_le hi)) (hi.trans right) (by rwa [e] : H+length w Q.d m M≤diff a i)
  unfold depth at h
  rw [e] at ne
  have b := extract (T:=T) (l:=l) (i:=i) f r.inc (by omega)
  rw [total f a (by omega : l≤k) eq] at b
  linarith

end Greedy.Mixed.Stride
