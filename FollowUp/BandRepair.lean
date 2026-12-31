module

public import FollowUp.BandInternal

/-!
# The two stages of repair suffice

Direct losses have a witness crossing the end of its initial row.
All other losses have a pair or triple witness straddling a small
direct loss. The union bound counts the final missing candidates.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

theorem Suitable.classify {T : List Band} {A W : Finset ℕ} {N : ℕ}
    (h : Suitable T) (r : Repair (pool N T) A) (hw : Block A W) (k : 2 ≤ W.card)
    (hz : total W ∈ pool N T) : Direct T N W ∨ Secondary T A W N := by
  have ne : W.Nonempty := card_pos.mp (by omega)
  let x := W.min' ne
  have hx : x ∈ W := W.min'_mem ne
  obtain ⟨s,hs,sel⟩ := mem_pool.mp (r.sub (hw.sub hx))
  have low (y : ℕ) (hy : y ∈ W) : s.lo*N < scale*y :=
    lt_of_lt_of_le sel.1 (Nat.mul_le_mul_left scale (W.min'_le y hy))
  by_cases outside : ∃ y ∈ W, threshold s.hi N ≤ y
  · exact Or.inl ⟨s,hs,low,⟨x,hx,threshold_iff.mpr sel.2.1⟩,outside⟩
  have high (y : ℕ) (hy : y ∈ W) : scale*y ≤ s.hi*N :=
    threshold_iff.mp (lt_of_not_ge (fun e => outside ⟨y,hy,e⟩))
  obtain ⟨c,hc,miss,cross,lim⟩ := h.internal_skip hs r.sub hw low high k hz
  have pair := secondary_limits (h.proper s hs) k low (h.bounds hz).2 (h.skip_floor r hc miss) lim
  exact Or.inr ⟨pair.1,c,hc,miss,cross,pair.2⟩

theorem Direct.charge {T : List Band} {A W : Finset ℕ} {N m : ℕ}
    (hd : Direct T N W) (h : Suitable T) (r : Repair (pool N T) A) (hw : Block A W)
    (k : 2 ≤ W.card) (hz : total W ∈ pool N T) (hm : 0 < m) (small : m*total W ≤ N) :
    total W ∈ charges A N m T := by
  obtain ⟨s,hs,low,cross⟩ := hd
  have ne : W.Nonempty := card_pos.mp (by omega)
  have hk := (h.length_bound (hw.sub.trans r.sub) k (h.bounds hz).2).1
  exact charges_has hs hw cross (active ne low hm small) k hk

theorem Suitable.early {T : List Band} {A : Finset ℕ} {N c m : ℕ}
    (h : Suitable T) (r : Repair (pool N T) A) (hc : c ∈ pool N T) (miss : c ∉ A)
    (hm : 2 ≤ m) (small : m*c ≤ N) : c ∈ charges A N m T := by
  obtain ⟨W,hw,k,sm⟩ := r.lost c hc miss
  rw [← sm] at hc small ⊢
  have hd := (h.classify r hw k hc).resolve_right (fun bad => by
    have := bad.1
    have := Nat.mul_le_mul_right (total W) hm
    omega)
  exact hd.charge h r hw k hc (by omega) small

theorem Suitable.charged {T : List Band} {A : Finset ℕ} {N : ℕ}
    (h : Suitable T) (r : Repair (pool N T) A) :
    pool N T \ A ⊆ allCharges A N T := by
  intro z hz
  obtain ⟨hc,ne⟩ := mem_sdiff.mp hz
  obtain ⟨W,hw,k,rfl⟩ := r.lost z hc ne
  rw [allCharges,mem_union,mem_union]
  rcases h.classify r hw k hc with direct|⟨_,c,mem,miss,cross,pair|triple⟩
  · exact Or.inl (Or.inl (direct.charge h r hw k hc (by decide) (by simpa using (h.bounds hc).2)))
  · have p := h.early r mem miss (by decide : 2 ≤ 2) pair.2
    exact Or.inl (Or.inr (mem_biUnion.mpr ⟨c,p,across_has hw cross pair.1⟩))
  have p := h.early r mem miss (by decide : 2 ≤ 3) triple.2
  exact Or.inr (mem_biUnion.mpr ⟨c,p,across_has hw cross triple.1⟩)

theorem Suitable.repair {T : List Band} (h : Suitable T) (N : ℕ) :
    ∃ A ⊆ Icc 1 N, ConsecutiveSumFree A ∧ totalCount N T ≤ A.card + repairCost T := by
  obtain ⟨A,r⟩ := repair_exists (pool N T) (fun _ hx => (mem_Icc.mp (h.range N hx)).1)
  have hle := le_trans (card_le_card (h.charged r)) (allCharges_bound A N T)
  rw [card_sdiff_of_subset r.sub,pool_card h.proper h.ordered] at hle
  exact ⟨A,r.sub.trans (h.range N),r.free,by omega⟩

end Greedy.Bands
