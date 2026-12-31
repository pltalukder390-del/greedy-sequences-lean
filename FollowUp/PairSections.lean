module

public import FollowUp.ExtremalEven

/-!
# Truncating a finite list and its adjacent sums

All sets use the ordinary order on the integers. The cut after a member
retains that member. A sum is recorded even when it exceeds the last term.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

def cut (S : Finset ℤ) (x : ℤ) := S.filter (· ≤ x)

def Adj (S : Finset ℤ) (a b : ℤ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ c ∈ S, a < c → b ≤ c

noncomputable def sums (S : Finset ℤ) : Finset ℤ := by
  classical
  exact ((S ×ˢ S).filter (fun p => Adj S p.1 p.2)).image (fun p => p.1+p.2)

def Below (S : Finset ℤ) (y : ℤ) := S ⊆ Ioc (0:ℤ) y

variable {S T : Finset ℤ} {x y z u v a b : ℤ} {n i : ℕ}

@[simp] theorem mem_cut : z ∈ cut S x ↔ z ∈ S ∧ z ≤ x := mem_filter

theorem cut_in (S : Finset ℤ) (x : ℤ) : cut S x ⊆ S := filter_subset _ _

theorem cut_eq (p : Below S x) : cut S x = S := by
  exact Subset.antisymm (cut_in _ _) (fun _ h => mem_cut.mpr ⟨h,(mem_Ioc.mp (p h)).2⟩)

theorem twice (S : Finset ℤ) (le : x ≤ y) : cut (cut S y) x = cut S x := by
  ext z
  simp only [mem_cut]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans le⟩,h.2⟩⟩

theorem Below.cut (p : Below S y) (x : ℤ) : Below (Pairs.cut S x) x := by
  intro z h
  obtain ⟨u,v⟩ := mem_cut.mp h
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp (p u)).1,v⟩

theorem adj_cut : Adj (cut S x) a b ↔ Adj S a b ∧ b ≤ x := by
  simp only [Adj,mem_cut]
  constructor
  · rintro ⟨⟨h,_⟩,⟨g,l⟩,lt,t⟩
    refine ⟨⟨h,g,lt,?_⟩,l⟩
    intro c hc ac
    exact (le_total c x).elim (fun e => t c ⟨hc,e⟩ ac) (fun e => l.trans e)
  rintro ⟨⟨h,g,lt,t⟩,l⟩
  exact ⟨⟨h,lt.le.trans l⟩,⟨g,l⟩,lt,fun c hc => t c hc.1⟩

theorem mem_sums : z ∈ sums S ↔ ∃ a b, Adj S a b ∧ a+b=z := by
  classical
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,g,e⟩ := mem_image.mp h
    exact ⟨a,b,(mem_filter.mp g).2,e⟩
  rintro ⟨a,b,g,e⟩
  exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨g.1,g.2.1⟩,g⟩,e⟩

theorem sum_cut_mem : z ∈ sums (cut S x) ↔ ∃ a b, Adj S a b ∧ b ≤ x ∧ a+b=z := by
  simp only [mem_sums,adj_cut,and_assoc]

theorem sums_sub (S : Finset ℤ) (x : ℤ) : sums (cut S x) ⊆ sums S := by
  intro z hz
  obtain ⟨a,b,h,_,e⟩ := sum_cut_mem.mp hz
  exact mem_sums.mpr ⟨a,b,h,e⟩

theorem sum_prefix (p : Below S y) (l : z ≤ x) :
    z ∈ sums (cut S x) ↔ z ∈ sums S := by
  refine ⟨fun h => sums_sub S x h,fun h => ?_⟩
  obtain ⟨a,b,g,e⟩ := mem_sums.mp h
  have := (mem_Ioc.mp (p g.1)).1
  exact sum_cut_mem.mpr ⟨a,b,g,by omega,e⟩

theorem sum_local (m : x ∈ S) (l : z ≤ 2*x) :
    z ∈ sums (cut S x) ↔ z ∈ sums S := by
  refine ⟨fun h => sums_sub S x h,fun h => ?_⟩
  obtain ⟨a,b,g,e⟩ := mem_sums.mp h
  have t : b ≤ x := by
    by_contra! bad
    have small : a < x := by omega
    exact bad.not_ge (g.2.2.2 x m small)
  exact sum_cut_mem.mpr ⟨a,b,g,t,e⟩

theorem free_iff : PairFree S ↔ ∀ z ∈ S, z ∉ sums S := by
  constructor
  · rintro h z hz mem
    obtain ⟨a,b,g,rfl⟩ := mem_sums.mp mem
    exact h a g.1 b g.2.1 g.2.2.1 g.2.2.2 hz
  intro h a ha b hb lt t mem
  exact h _ mem (mem_sums.mpr ⟨a,b,⟨ha,hb,lt,t⟩,rfl⟩)

theorem free_cut (h : PairFree S) (x : ℤ) : PairFree (cut S x) :=
  free_iff.mpr fun _ mem hit => free_iff.mp h _ (cut_in _ _ mem) (sums_sub _ _ hit)

theorem Adj.higher (h : Adj S a b) (g : Adj S u v) (lt : a < u) :
    a+b+2 ≤ u+v := by
  have := h.2.2.2 u g.1 lt
  have := g.2.2.1
  omega

theorem Adj.unique (h : Adj S a b) (g : Adj S a v) : b=v :=
  le_antisymm (h.2.2.2 v g.2.1 g.2.2.1) (g.2.2.2 b h.2.1 h.2.2.1)

theorem separated (p : z ∈ sums S) : z+1 ∉ sums S := by
  intro h
  obtain ⟨a,b,g,e⟩ := mem_sums.mp p
  obtain ⟨u,v,t,f⟩ := mem_sums.mp h
  rcases lt_trichotomy a u with l|rfl|l
  · have := g.higher t l
    omega
  · have := g.unique t
    omega
  have := t.higher g l
  omega

end Greedy.Pairs
