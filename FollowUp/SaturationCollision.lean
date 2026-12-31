module

public import FollowUp.SaturationShort

/-!
# Two conflicting residue classes suffice for a bound
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

variable {F G : Form} {L : List Form} {a : ℕ → ℤ} {x y z M N : ℤ}

theorem Critical.disjoint_head (c : Critical (F::L) M) (inc : StrictMono a)
    (w : Covered (F::L) a x (x+M)) (f : G ∈ L)
    (lo : x ≤ z) (hi : z < x+M) (u : Output F a z) (v : Output G a z) : False := by
  have p := c.rules F List.mem_cons_self
  have l := capacity_M c.pos p.1 p.2 inc x
  have r := total_bound c.pos c.rules.tail inc x
  have e := card_union_add_card_inter (sites F a x (x+M)) (allSites L a x (x+M))
  rw [← all_cons,w.whole,Int.card_Ico,add_sub_cancel_left] at e
  have t : z ∈ sites F a x (x+M) ∩ allSites L a x (x+M) :=
    mem_inter.mpr ⟨site_iff.mpr ⟨lo,hi,u⟩,all_iff.mpr ⟨lo,hi,G,f,v⟩⟩
  have := card_pos.mpr ⟨z,t⟩
  have total : portion M F + load M L = M.toNat := c.total
  omega

theorem Class.shift (v : Class F z) (p : F.slope ∣ M) (d : M ∣ z-x) : Class F x := by
  unfold Class
  rw [show x-offset F = z-offset F-(z-x) by omega]
  exact dvd_sub v (dvd_trans p d)

theorem Critical.conflict (c : Critical (F::L) M) (f : G ∈ L)
    (m : M ≤ N) (b : Ready F M N) (e : Ready G M N)
    (u : Class F z) (v : Class G z) : Uniform (F::L) N := by
  intro a inc x y w
  by_contra! long
  obtain ⟨t,l,r,d⟩ := period_shift c.pos x z
  have p : F ∈ F::L := List.mem_cons_self
  have q := List.mem_cons_of_mem F f
  apply c.disjoint_head inc (w.sub (le_refl x) (by omega)) f l r
  · exact (c.aligned inc w p (b.extend long) l (by omega)).mpr (u.shift (c.rules F p).2 d)
  exact (c.aligned inc w q (e.extend long) l (by omega)).mpr (v.shift (c.rules G q).2 d)

theorem Critical.conflict_bound (c : Critical (F::L) M) (f : G ∈ L)
    (m : M ≤ N) (b : Ready F M N) (e : Ready G M N)
    (u : Class F z) (v : Class G z)
    (r : Generates {H | H ∈ F::L} a) (i : ℕ) : a (i+1)-a i ≤ N :=
  (c.conflict f m b e u v).gap (fun H g => (c.rules H g).1) r i

end Greedy.Saturation
