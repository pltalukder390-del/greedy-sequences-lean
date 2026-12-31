module

public import FollowUp.MixedLive

/-!
# A block argument gives a legal trial outside any finite set
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

variable {F Q : Form} {a : ℕ → ℤ} {n w B m : ℕ} {x H G p : ℤ}

theorem free (room : Room F w) (inc : StrictMono a) (pos : ∀ i, 0<a i)
    (lo : a n<x) (s : Finset ℤ) (small : s.card<B) :
    ∃ y, x≤y ∧ y<x+↑(w*B) ∧ Allowed F a (n+1) y ∧ y∉s := by
  have seq (i : Fin B) : ∃ y : ℤ,
      x+↑(w*i.val)≤y ∧ y<x+↑(w*(i.val+1)) ∧ Allowed F a (n+1) y := by
    obtain ⟨j,hj,ok⟩ := room a inc pos n (x+↑(w*i.val)) (by omega)
    exact ⟨_,by omega,by rw [Nat.mul_add,Nat.mul_one]; omega,ok⟩
  choose f hf using seq
  have mono : StrictMono f := by
    intro i j hij
    have t : w*(i.val+1)≤w*j.val := Nat.mul_le_mul_left _ hij
    have := (hf i).2.1
    have := (hf j).1
    omega
  by_contra! no
  have all (i : Fin B) : f i ∈ s := by
    obtain ⟨l,r,ok⟩ := hf i
    have t : w*(i.val+1)≤w*B := Nat.mul_le_mul_left _ i.isLt
    exact no _ (by omega) (by omega) ok
  let g : Fin B → {y // y∈s} := fun i => ⟨f i, all i⟩
  have inj : Function.Injective g := fun _ _ e => mono.injective (congrArg Subtype.val e)
  have t := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin,Fintype.card_coe] at t
  omega

theorem free_mark (room : Room F w) (r : Run F Q a)
    (unit : Q.slope=1) (hp : 0<p) (low : ∀ j<Q.d, -p≤pref Q j)
    (past : ∀ j<n, diff a j≤G) (cap : p^m * (p*(Q.d*G)) < (p+1)^m*H)
    (hh : 0<H) (extra : Finset ℤ) (roomy : Q.d*m+extra.card<B) :
    ∃ y, a n+H≤y ∧ y<a n+H+↑(w*B) ∧ Allowed F a (n+1) y ∧
      Fresh Q a (n+1) y ∧ y∉extra := by
  let old := (live Q a n H).image (Q.value a)
  have bound : (old ∪ extra).card < B := by
    have u : old.card≤Q.d*m := card_image_le.trans (count_live r.inc unit hp low past cap)
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨y,l,h,ok,avoid⟩ := free room r.inc r.pos (show a n<a n+H by omega) _ bound
  refine ⟨y,l,h,ok,?_,fun he => avoid (mem_union_right _ he)⟩
  intro i hi eq
  exact avoid (mem_union_left _ (mem_image.mpr ⟨i,mem_live.mpr ⟨by omega,by omega⟩,eq⟩))

end Greedy.Mixed
