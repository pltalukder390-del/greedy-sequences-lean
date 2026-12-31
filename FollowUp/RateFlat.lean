module

public import FollowUp.RateAffine

/-!
# Consistency within a cell

Grid indices at the two endpoints agree for all multipliers and all
lengths up to K. The height M/x can only decrease as x moves right,
so any participating label at a later site was already available at
the first site.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def Flat (b : Box) (W K x y : ℕ) : Prop :=
  ∀ g ∈ b.F, ∀ k ∈ Icc 1 K, index W (k*x) g = index W (k*y) g

structure Allocation (b : Box) (K L W M : ℕ) (win : ℕ → Label) : Prop where
  smooth : Smooth b K L
  pl : 0 < L
  pw : 0 < W
  big : large K b.G W M
  co : Coherent (arena K M) (options b W M) win

def Ticket (b : Box) (L W M x g : ℕ) (t : Label) : Prop :=
  g ∈ b.I ∧ t.1 = index W x g ∧ t.2 < low L (M/x) (b.w g)

variable {b : Box} {A : Finset ℕ} {K L W N M u x y z g k : ℕ} {win : ℕ → Label}

theorem transplant_iff :
    x ∈ transplant b A K L W N M u win ↔ x ∈ arena K M ∧
      ∃ g, Ticket b L W M x g (win x) ∧ g ∈ b.F ∧ translate W N M u g x ∈ A := by
  rw [transplant,mem_kept,wanted,prefer,mem_layer]
  constructor
  · rintro ⟨hx,g,hg,j,t⟩
    obtain ⟨hi,hs⟩ := mem_inter.mp hg
    exact ⟨hx,g,⟨hi,j,t⟩,mem_feasible.mp hs⟩
  rintro ⟨hx,g,⟨hi,j,t⟩,hs⟩
  exact ⟨hx,g,mem_inter.mpr ⟨hi,mem_feasible.mpr hs⟩,j,t⟩

theorem Allocation.identify (a : Allocation b K L W M win)
    (hx : x ∈ transplant b A K L W N M u win) (hg : g ∈ b.F)
    (j : (win x).1 = index W x g) : translate W N M u g x ∈ A := by
  obtain ⟨ar,d,hd,hf,hit⟩ := transplant_iff.mp hx
  have e := a.smooth.injective a.pw a.big.grid ar hf hg (hd.2.1.symm.trans j)
  exact e ▸ hit

theorem between_arena (hx : x ∈ arena K M) (hy : y ∈ arena K M)
    (l : x ≤ z) (r : z ≤ y) : z ∈ arena K M := by
  obtain ⟨⟨p,_⟩,e⟩ := mem_arena.mp hx
  have := (mem_arena.mp hy).1.2
  exact mem_arena.mpr ⟨⟨p.trans l,by omega⟩,lt_of_lt_of_le e (Nat.mul_le_mul_left K l)⟩

theorem Flat.subcell (h : Flat b W K x y) (l : x ≤ z) (r : z ≤ y) : Flat b W K x z :=
  fun d hd t ht => (index_sandwich (h d hd t ht)
    (Nat.mul_le_mul_left t l) (Nat.mul_le_mul_left t r)).symm

theorem Flat.indices (h : Flat b W K x y) (pk : 1 ≤ K) (hg : g ∈ b.F) :
    index W x g = index W y g := by
  simpa using h g hg 1 (mem_Icc.mpr ⟨le_rfl,pk⟩)

theorem Flat.options_subset (h : Flat b W K x y) (hx : x ∈ arena K M)
    (le : x ≤ y) : options b W M y ⊆ options b W M x := by
  have hl : M/y ≤ M/x := Nat.div_le_div_left le (mem_arena.mp hx).1.1
  intro t ht
  obtain ⟨k,hk,hm⟩ := mem_biUnion.mp ht
  obtain ⟨p,r⟩ := mem_Icc.mp hk
  have lim : k ≤ M/x := r.trans hl
  obtain ⟨d,hd,j,w⟩ := mem_layer.mp hm
  have e := h d hd k (mem_Icc.mpr ⟨p,lim.trans (height_range hx).2⟩)
  exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨p,lim⟩,mem_layer.mpr ⟨d,hd,j.trans e.symm,w⟩⟩

theorem Ticket.move {t : Label} (tk : Ticket b L W M x g t)
    (hx : x ∈ arena K M) (le : x ≤ y) (eq : index W x g = index W y g) :
    Ticket b L W M y g t := by
  obtain ⟨hi,hj,hw⟩ := tk
  have hl : M/y ≤ M/x := Nat.div_le_div_left le (mem_arena.mp hx).1.1
  have : M/y*b.w g/L ≤ M/x*b.w g/L := Nat.div_le_div_right (Nat.mul_le_mul_right _ hl)
  refine ⟨hi,hj.trans eq,?_⟩
  unfold low at *
  omega

theorem Allocation.along (a : Allocation b K L W M win) (h : Flat b W K x y)
    (hx : x ∈ arena K M) (hy : y ∈ arena K M) (le : x ≤ y)
    (tk : Ticket b L W M x g (win x)) :
    win y = win x ∧ Ticket b L W M y g (win y) := by
  have pk := (height_range hx).1.trans (height_range hx).2
  have ty := tk.move hx le (h.indices pk (a.smooth.inner tk.1))
  have mv : win x ∈ menu b W y :=
    mem_layer.mpr ⟨g,a.smooth.inner ty.1,ty.2.1,
      lt_of_lt_of_le ty.2.2 (Nat.sub_le _ _)⟩
  have eq := a.co.agree y hy x hx (h.options_subset hx le (a.co.mem y hy))
    (menu_joint b W y (height_range hy).1 mv)
  exact ⟨eq,by rw [eq];exact ty⟩

theorem Allocation.cell (a : Allocation b K L W M win) (h : Flat b W K x y)
    (hx : x ∈ arena K M) (hy : y ∈ arena K M) (le : x ≤ y)
    (tk : Ticket b L W M x g (win x)) :
    y ∈ transplant b A K L W N M u win ↔ translate W N M u g y ∈ A := by
  have t := (a.along h hx hy le tk).2
  have hg := a.smooth.inner t.1
  exact ⟨fun hm => a.identify hm hg t.2.1,fun ht =>
    transplant_iff.mpr ⟨hy,g,t,hg,ht⟩⟩

end Greedy.Rates
