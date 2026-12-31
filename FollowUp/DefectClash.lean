module

public import FollowUp.DefectLocal

/-!
# A collision or a vacant window on every sufficiently long block
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

structure Clash (F G : Form) (B : ℤ) : Prop where
  pos : 0 < B
  left : Deep F B
  right : Deep G B
  meet : ∀ x : ℤ, ∃ z, x ≤ z ∧ z < x+B ∧ Class F z ∧ Class G z

variable {F G : Form} {L : List Form} {a : ℕ → ℤ} {x y z B M D C : ℤ}

theorem clash_of_common (f : Deep F B) (g : Deep G B)
    (lo : 0 < D) (hi : D ≤ B) (u : F.slope ∣ D) (v : G.slope ∣ D)
    (p : Class F z) (q : Class G z) : Clash F G B := by
  refine ⟨by omega,f,g,?_⟩
  intro x
  obtain ⟨t,l,r,d⟩ := period_shift lo x z
  exact ⟨t,l,by omega,p.shift u d,q.shift v d⟩

theorem Clash.pays (h : Clash F G B) (p : Positive F) (q : Positive G)
    (inc : StrictMono a) (x : ℤ) : 1 ≤ loss F G a x (x+B) := by
  by_contra! small
  unfold loss at small
  have nf : 0 ≤ misses F a x (x+B) := by unfold misses; positivity
  have ng : 0 ≤ misses G a x (x+B) := by unfold misses; positivity
  have nj : 0 ≤ joint F G a x (x+B) := by unfold joint; positivity
  obtain ⟨z,l,r,u,v⟩ := h.meet x
  have df : Dense F a x (x+B) := dense_of_zero (by omega)
  have dg : Dense G a x (x+B) := dense_of_zero (by omega)
  have af := df.mark p inc (by rw [add_sub_cancel_left]; exact h.left) l r u
  have ag := dg.mark q inc (by rw [add_sub_cancel_left]; exact h.right) l r v
  have both : z ∈ sites F a x (x+B) ∩ sites G a x (x+B) :=
    mem_inter.mpr ⟨site_iff.mpr ⟨l,r,af⟩,site_iff.mpr ⟨l,r,ag⟩⟩
  have := card_pos.mpr ⟨z,both⟩
  unfold joint at small nj
  omega

theorem Clash.many (h : Clash F G B) (p : Positive F) (q : Positive G)
    (inc : StrictMono a) (k : ℕ) (x : ℤ) : (k:ℤ) ≤ loss F G a x (x+k*B) :=
  loss_repeat p q a h.pos (h.pays p q inc) k x

theorem Clash.cover_limit (h : Clash F G B) (m : 0 < M)
    (c : Common (F::G::L) M) (inc : StrictMono a)
    (f : F.slope ≤ C) (g : G.slope ≤ C) (k : ℕ)
    (w : Covered (F::G::L) a x (x+k*B)) :
    M*k ≤ C*(allowance (F::G::L) M (k*B) - M*(k*B)) := by
  have p := (c F List.mem_cons_self).1
  have q := (c.tail G List.mem_cons_self).1
  have b := h.pos
  have u : 0 ≤ (k:ℤ)*B := by positivity
  have t := scaled_budget m c inc (show x ≤ x+k*B by omega) f g
  rw [w.whole,Int.card_Ico,add_sub_cancel_left,Int.toNat_of_nonneg u] at t
  have e := mul_le_mul_of_nonneg_left (h.many p q inc k x) m.le
  linarith only [t,e]

theorem Clash.bound (h : Clash F G B) (m : 0 < M)
    (c : Common (F::G::L) M) (f : F.slope ≤ C) (g : G.slope ≤ C) (k : ℕ)
    (ok : C*(allowance (F::G::L) M (k*B) - M*(k*B)) < M*k) :
    Uniform (F::G::L) (k*B) := by
  intro a inc x y w
  by_contra! long
  exact ok.not_ge (h.cover_limit m c inc f g k (w.sub (le_refl x) (by omega)))

end Greedy.Defect
