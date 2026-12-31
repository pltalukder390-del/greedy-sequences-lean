module

public import FollowUp.RateFrontier

/-!
# Repairing a transplanted set

All original violations cross grid boundaries. Every new witness
either was already consecutive or contains a deleted candidate.
This yields a complete accounting in the finite frontiers.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def Guarded (C I : Finset ℕ) : Prop :=
  ∀ B, Block C B → 2 ≤ B.card → total B ∈ C → ∃ c ∈ I, Crosses B c

theorem old_or_cut {A B C : Finset ℕ} (sub : A ⊆ C) (hb : Block A B) :
    Block C B ∨ ∃ c ∈ C \ A, Crosses B c := by
  by_cases h : ∃ c ∈ C \ A, Crosses B c
  · exact Or.inr h
  left
  refine ⟨hb.sub.trans sub,?_⟩
  intro x hx y hy z hz l r
  by_cases keep : z ∈ A
  · exact hb.convex x hx y hy z keep l r
  have lt : x < z := lt_of_le_of_ne l (fun e => keep (e ▸ hb.sub hx))
  exact False.elim (h ⟨z,mem_sdiff.mpr ⟨hz,keep⟩,⟨x,hx,lt⟩,y,hy,r⟩)

theorem Guarded.trace {C I A : Finset ℕ} {K M : ℕ} (h : Guarded C I)
    (sub : C ⊆ arena K M) (r : Repair C A) (t : ℕ) :
    ∀ z ∈ C \ A, K*z ≤ t*M → z ∈ frontier A K I t := by
  induction t with
  | zero =>
    intro z hz le
    have := (mem_arena.mp (sub (mem_sdiff.mp hz).1)).2
    omega
  | succ t ih =>
    intro z hz le
    obtain ⟨hc,miss⟩ := mem_sdiff.mp hz
    obtain ⟨B,hb,len,rfl⟩ := r.lost z hc miss
    have ins := (hb.sub.trans r.sub).trans sub
    have hr := term_range ins len (mem_arena.mp (sub hc)).1.2
    rw [frontier,mem_union]
    right
    rcases old_or_cut r.sub hb with old|⟨c,cut,cross⟩
    · obtain ⟨c,ci,cross⟩ := h _ old len hc
      exact arises (initial t ci) hb cross hr
    have prior := straddle_cost ins cross
    rw [Nat.succ_mul] at le
    exact arises (ih c cut (by omega)) hb cross hr

theorem Guarded.bound {C I A : Finset ℕ} {K M : ℕ} (h : Guarded C I)
    (sub : C ⊆ arena K M) (r : Repair C A) :
    C.card ≤ A.card + I.card*(1+K^2)^K := by
  have incl : C \ A ⊆ frontier A K I K := by
    intro z hz
    exact h.trace sub r K z hz (Nat.mul_le_mul_left _ (mem_arena.mp (sub (mem_sdiff.mp hz).1)).1.2)
  have bound := (card_le_card incl).trans (frontier_bound A K I K)
  rw [card_sdiff_of_subset r.sub] at bound
  omega

variable {b : Box} {A : Finset ℕ} {K L W N M u : ℕ} {win : ℕ → Label}

theorem transplant_sub : transplant b A K L W N M u win ⊆ arena K M :=
  fun _ hx => (mem_kept.mp hx).1

theorem Allocation.guarded (a : Allocation b K L W M win) (free : ConsecutiveSumFree A)
    (N u : ℕ) : Guarded (transplant b A K L W N M u win) (cuts b W M K) := by
  intro B hb hk hsum
  have ne : B.Nonempty := card_pos.mp (by omega)
  let x := B.min' ne
  let y := B.max' ne
  have hx : x ∈ B := B.min'_mem ne
  have hy : y ∈ B := B.max'_mem ne
  have bd (t : ℕ) (ht : t ∈ B) : x ≤ t ∧ t ≤ y := ⟨B.min'_le t ht,B.le_max' t ht⟩
  have lim := (mem_arena.mp (transplant_sub (hb.sub hy))).1.2
  by_contra fail
  have none (c : ℕ) (hc : c ∈ cuts b W M K) (l : x < c) : y < c :=
    lt_of_not_ge (fun r => fail ⟨c,hc,⟨x,hx,l⟩,y,hy,r⟩)
  exact a.excludes free hb hk hx hy bd (flat_if_uncut (bd y hy).1 lim none) hsum

def width (G K : ℕ) : ℕ := G*K^3*(1+K^2)^K

theorem Smooth.patch_cost (s : Smooth b K L) (pk : 0 < K) (M : ℕ) :
    K*((cuts b (width b.G K) M K).card*(1+K^2)^K) ≤ M := by
  apply (Nat.mul_le_mul_left_iff (Nat.mul_pos s.top (Nat.pow_pos (n := 2) pk))).mp
  calc
    _ = width b.G K*(cuts b (width b.G K) M K).card := by unfold width;ring
    _ ≤ _ := s.cut_size _ M

end Greedy.Rates
