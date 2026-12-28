module

public import Conjectures.Orbit.Compute

/-!
# A sharp upper bound on the span

The second gap in a pair equals two plus the change in the number of
parts. This telescopes on a cycle. The sum of first parts over the
complete composition space is 2^H-1. In particular, attaining the
largest possible period is equivalent to attaining the largest span.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Orbit

variable {H : ℕ} {w : Parts}

theorem length_step (hH : 0 < H) (hw : Valid H w) :
    sndGap w + w.length = 2 + (advance w).length := by
  match w with
  | [] => have := hw.1; simp at this; omega
  | [x] => simp [sndGap,advance,ones]; omega
  | x::y::u =>
    have := hw.2 y (by simp)
    simp [sndGap,advance,ones]
    omega

theorem distance_first (hH : 0 < H) (t : ℕ) :
    distance H t + H = 2*t + (∑ j ∈ range t, fstGap (atTime H j)) + (atTime H t).length := by
  induction t with
  | zero => simp [distance,ones]
  | succ t ih =>
    rw [distance,weight,sum_range_succ,time_succ]
    have := length_step hH (time_valid H t)
    omega

theorem time_inj (hH : 0 < H) :
    Set.InjOn (atTime H) ↑(range (firstReturn H hH)) := by
  have not_before {i j : ℕ} (hj : j < firstReturn H hH) (hlt : i < j)
      (he : atTime H i = atTime H j) : False := by
    have hh : atTime H (i+(j-i)) = atTime H i := by rw [Nat.add_sub_of_le hlt.le,he]
    have := return_min hH (by omega) (cancel_time hH hh)
    omega
  intro i hi j hj he
  rcases lt_trichotomy i j with hl|hl|hl
  · exact (not_before (mem_range.mp hj) hl he).elim
  · exact hl
  · exact (not_before (mem_range.mp hi) hl he.symm).elim

noncomputable def cycleSet (H : ℕ) (hH : 0 < H) : Finset Parts :=
  (range (firstReturn H hH)).image (atTime H)

theorem cycle_subset (hH : 0 < H) : cycleSet H hH ⊆ covers (H-1) := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  apply in_cover
  rw [Nat.sub_add_cancel hH]
  exact time_valid _ _

theorem cycle_card (hH : 0 < H) : (cycleSet H hH).card = firstReturn H hH := by
  rw [cycleSet,card_image_iff.mpr (time_inj hH),card_range]

theorem span_sum (hH : 0 < H) :
    distance H (firstReturn H hH) =
      2*firstReturn H hH + ∑ w ∈ cycleSet H hH, fstGap w := by
  have he := distance_first hH (firstReturn H hH)
  rw [(return_spec hH).2,ones,List.length_replicate] at he
  rw [cycleSet,sum_image (time_inj hH)]
  omega

private theorem positive_head {n : ℕ} (hw : w ∈ covers n) :
    ∃ x xs, w = x::xs ∧ 0 < x := by
  induction n generalizing w with
  | zero =>
    rw [covers,mem_singleton] at hw
    exact ⟨1,[],hw,by decide⟩
  | succ n ih =>
    rw [covers,mem_union] at hw
    rcases hw with h|h
    · obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact ⟨1,v,rfl,by decide⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨x,xs,rfl,_⟩ := ih hv
      exact ⟨x+1,xs,rfl,by omega⟩

theorem cover_stats (n : ℕ) :
    (covers n).card = 2^n ∧ (∑ w ∈ covers n, fstGap w) + 1 = 2*2^n := by
  induction n with
  | zero => simp [covers,fstGap]
  | succ n ih =>
    have hi : Function.Injective (fun w : Parts => 1::w) :=
      fun _ _ he => (List.cons.inj he).2
    have hb : Function.Injective bump := by
      intro u v he
      cases u <;> cases v <;> simp [bump] at he ⊢
      exact he
    have hd : Disjoint ((covers n).image (1::·)) ((covers n).image bump) := by
      apply disjoint_left.mpr
      intro w hu hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hu
      obtain ⟨v,hv,he⟩ := mem_image.mp hv
      obtain ⟨x,xs,rfl,hx⟩ := positive_head hv
      have h : x+1 = 1 := (List.cons.inj he).1
      omega
    rw [covers,card_union_of_disjoint hd,card_image_of_injective _ hi,
        card_image_of_injective _ hb,sum_union hd,sum_image hi.injOn,sum_image hb.injOn]
    have hs : (∑ x ∈ covers n, fstGap (bump x)) =
        (∑ x ∈ covers n, fstGap x) + (covers n).card := by
      rw [← sum_const_nat (s := covers n) (f := fun _ => 1) (m := 1) (by simp) |>.trans
        (Nat.mul_one _),← sum_add_distrib]
      apply sum_congr rfl
      intro w hw
      obtain ⟨x,xs,rfl,_⟩ := positive_head hw
      rfl
    rw [hs,sum_const_nat (m := 1) (by intros; rfl),pow_succ]
    omega

theorem span_bound (hH : 0 < H) :
    let E := firstReturn H hH
    distance H E + 1 ≤ 2*E + 2^H ∧
    distance H E + 1 ≤ 2^(H+1) ∧
    (distance H E + 1 = 2^(H+1) ↔ 2*E = 2^H) := by
  intro E
  have hp : 2^H = 2*2^(H-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hH,pow_succ,Nat.mul_comm]
  have hc := cover_stats (H-1)
  have hl : 2*E ≤ 2^H := period_bound hH
  have he := span_sum hH
  have ht := sum_le_sum_of_subset (f := fstGap) (cycle_subset hH)
  unfold E at *
  rw [pow_succ]
  refine ⟨by omega,by omega,fun h => by omega,fun h => ?_⟩
  have hfull : cycleSet H hH = covers (H-1) :=
    eq_of_subset_of_card_le (cycle_subset hH) (by rw [cycle_card]; omega)
  rw [hfull] at he
  omega

theorem periodSpan_bound (p : ℕ) (hp : 2 ≤ p) :
    let L := (periodSpan p).1
    let V := (periodSpan p).2
    V+1 ≤ L+2^(p-1) ∧ V+1 ≤ 2^p ∧ (V+1 = 2^p ↔ L = 2^(p-1)) := by
  rw [periodSpan_eq p hp]
  have h := span_bound (H := p-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
  exact h

end Greedy.Orbit
