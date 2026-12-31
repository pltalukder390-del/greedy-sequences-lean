module

public import FollowUp.BandBounds

/-!
# A new internal sum requires an earlier omission

If a retained block stays in one row, its sum is excluded by periodic
avoidance unless a candidate strictly between its endpoints was omitted.
Threshold rows prevent such omissions from propagating beyond one step.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

theorem Suitable.internal_skip {T : List Band} {s : Band} {A W : Finset ℕ} {N : ℕ}
    (h : Suitable T) (hs : s ∈ T) (sub : A ⊆ pool N T) (hw : Block A W)
    (low : ∀ x ∈ W, s.lo*N < scale*x) (high : ∀ x ∈ W, scale*x ≤ s.hi*N)
    (k : 2 ≤ W.card) (hz : total W ∈ pool N T) :
    ∃ c ∈ pool N T, c ∉ A ∧ Crosses W c ∧ scale*c ≤ s.hi*N := by
  have ne : W.Nonempty := card_pos.mp (by omega)
  let x := W.min' ne
  let y := W.max' ne
  have hx : x ∈ W := W.min'_mem ne
  have hy : y ∈ W := W.max'_mem ne
  have accept (z : ℕ) (hz' : z ∈ W) : s.w.testBit (z%s.p) = true :=
    h.ordered.accepts hs (sub (hw.sub hz')) (low z hz') (high z hz')
  have into : W ⊆ run s.p s.w x y := by
    intro z hmem
    exact mem_run.mpr ⟨⟨W.min'_le z hmem,W.le_max' z hmem⟩,accept z hmem⟩
  have out : ¬run s.p s.w x y ⊆ W := by
    intro rev
    have eq : run s.p s.w x y = W := Subset.antisymm rev into
    have hk := (h.length_bound (hw.sub.trans sub) k (h.bounds hz).2).1
    obtain ⟨d,hd,sel⟩ := mem_pool.mp hz
    have av := h.clean s hs d hd W.card k hk (overlap ne low high sel)
    have bad := av x y (accept x hx) (congrArg card eq)
    rw [eq] at bad
    exact Bool.noConfusion (sel.2.2.symm.trans bad)
  obtain ⟨c,hc,missing⟩ := not_subset.mp out
  obtain ⟨⟨lc,rc⟩,bit⟩ := mem_run.mp hc
  have l := lt_of_lt_of_le (low x hx) (Nat.mul_le_mul_left scale lc)
  have r := le_trans (Nat.mul_le_mul_left scale rc) (high y hy)
  have absent : c ∉ A := fun ha => missing (hw.convex x hx y hy c ha lc rc)
  have lt : x < c := lt_of_le_of_ne lc (fun e => missing (e ▸ hx))
  exact ⟨c,mem_pool.mpr ⟨s,hs,l,r,bit⟩,absent,⟨⟨x,hx,lt⟩,y,hy,rc⟩,r⟩

theorem Suitable.skip_floor {T : List Band} {A : Finset ℕ} {N c : ℕ}
    (h : Suitable T) (r : Repair (pool N T) A) (hc : c ∈ pool N T) (miss : c ∉ A) :
    N < 4*c := by
  obtain ⟨W,hw,k,sm⟩ := r.lost c hc miss
  rw [← sm] at hc ⊢
  exact (h.length_bound (hw.sub.trans r.sub) k (h.bounds hc).2).2

def Direct (T : List Band) (N : ℕ) (W : Finset ℕ) : Prop :=
  ∃ s ∈ T, (∀ x ∈ W, s.lo*N < scale*x) ∧ Crosses W (threshold s.hi N)

def Secondary (T : List Band) (A W : Finset ℕ) (N : ℕ) : Prop :=
  N < 2*total W ∧ ∃ c ∈ pool N T, c ∉ A ∧ Crosses W c ∧
    ((W.card = 2 ∧ 2*c ≤ N) ∨ (W.card = 3 ∧ 3*c ≤ N))

theorem secondary_limits {s : Band} {W : Finset ℕ} {N c : ℕ}
    (good : Proper s) (k : 2 ≤ W.card) (low : ∀ x ∈ W, s.lo*N < scale*x)
    (hz : total W ≤ N) (floorC : N < 4*c) (hc : scale*c ≤ s.hi*N) :
    N < 2*total W ∧ ((W.card = 2 ∧ 2*c ≤ N) ∨ (W.card = 3 ∧ 3*c ≤ N)) := by
  have ne : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨_,_,_,four,three,two⟩ := good
  have f : scale ≤ 4*s.lo :=
    four.resolve_left (fun e => (not_le.mpr floorC) (proper_high e hc))
  have large := total_low ne (fun x hx => proper_low f (low x hx))
  have := Nat.mul_le_mul_right N k
  have upper : W.card ≤ 3 := by
    by_contra! bad
    have := Nat.mul_le_mul_right N bad
    omega
  refine ⟨by omega,?_⟩
  rcases show W.card = 2 ∨ W.card = 3 by omega with pair|triple
  · left
    refine ⟨pair,?_⟩
    rcases two with h|h
    · exact proper_high h hc
    have impossible := total_low ne (fun x hx => proper_low h (low x hx))
    rw [pair] at impossible
    omega
  right
  refine ⟨triple,?_⟩
  rcases three with h|h
  · exact proper_high h hc
  have impossible := total_low ne (fun x hx => proper_low h (low x hx))
  rw [triple] at impossible
  omega

end Greedy.Bands
