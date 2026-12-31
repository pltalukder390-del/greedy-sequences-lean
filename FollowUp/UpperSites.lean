module

public import FollowUp.BandGreedy

/-!
# Pair sums, unforced holes and terminal blocks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

def tested (k : ℕ) : Prop := k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8

instance (k : ℕ) : Decidable (tested k) := by unfold tested; infer_instance

def Free (A : Finset ℕ) : Prop :=
  ∀ l h : ℕ, tested (Icc l h ∩ A).card → (∑ x ∈ Icc l h ∩ A, x) ∉ A

theorem of_all {A : Finset ℕ} (h : ConsecutiveSumFree A) : Free A := by
  intro l r t
  apply h
  unfold tested at t
  omega

structure Next (A : Finset ℕ) (l h : ℕ) : Prop where
  lt : l < h
  left : l ∈ A
  right : h ∈ A
  clear : ∀ x ∈ A, x ≤ l ∨ h ≤ x

def Forced (A : Finset ℕ) (z : ℕ) : Prop :=
  ∃ l h, Next A l h ∧ l+h=z

def Hole (A : Finset ℕ) (z : ℕ) : Prop := z ∉ A ∧ ¬ Forced A z

/-- The last k members through j have total v. The empty suffix is allowed. -/
def Trail (A : Finset ℕ) (j k v : ℕ) : Prop :=
  ∃ l ≤ j+1, (Icc l j ∩ A).card = k ∧ (∑ x ∈ Icc l j ∩ A, x) = v

variable {A : Finset ℕ} {l h j k v : ℕ}

theorem Next.cut (p : Next A l h) : Icc l h ∩ A = {l,h} := by
  ext x
  simp only [mem_inter,mem_Icc,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have := p.clear x c
    omega
  · rintro (rfl|rfl)
    · exact ⟨⟨le_rfl,p.lt.le⟩,p.left⟩
    · exact ⟨⟨p.lt.le,le_rfl⟩,p.right⟩

theorem Forced.absent (f : Free A) (p : Forced A v) : v ∉ A := by
  obtain ⟨a,b,g,rfl⟩ := p
  have u := f a b
  rw [g.cut] at u
  simpa [g.lt.ne,tested] using u

theorem Trail.zero (A : Finset ℕ) (j : ℕ) : Trail A j 0 0 := by
  refine ⟨j+1,le_rfl,?_⟩
  simp

theorem Trail.skip (p : Trail A j k v) (a : j+1 ∉ A) : Trail A (j+1) k v := by
  obtain ⟨u,b,c,s⟩ := p
  refine ⟨u,by omega,?_⟩
  have hh : Icc u (j+1) ∩ A = Icc u j ∩ A := by
    ext x
    simp only [mem_inter,mem_Icc]
    by_cases e : x = j+1
    · simp [e,a]
    · have eq : x ≤ j+1 ↔ x ≤ j := by omega
      rw [eq]
  rw [hh]
  exact ⟨c,s⟩

theorem Trail.take (p : Trail A j k v) (a : j+1 ∈ A) :
    Trail A (j+1) (k+1) (v+(j+1)) := by
  obtain ⟨u,b,c,s⟩ := p
  refine ⟨u,by omega,?_⟩
  have hh : Icc u (j+1) ∩ A = insert (j+1) (Icc u j ∩ A) := by
    ext x
    simp only [mem_inter,mem_Icc,mem_insert]
    by_cases e : x = j+1
    · simp [e,a,b]
    · have eq : x ≤ j+1 ↔ x ≤ j := by omega
      simp [e,eq]
  have hn : j+1 ∉ Icc u j ∩ A := by simp
  rw [hh,card_insert_of_notMem hn,sum_insert hn,c,s,add_comm (j+1)]
  exact ⟨rfl,rfl⟩

theorem Trail.ban (p : Trail A j k v) (f : Free A) (hk : tested k) : v ∉ A := by
  obtain ⟨u,_,c,s⟩ := p
  rw [← s]
  exact f u j (c.symm ▸ hk)

theorem Trail.force (p : Trail A j 2 v) : Forced A v := by
  obtain ⟨u,_,c,s⟩ := p
  obtain ⟨a,b,ne,e⟩ := card_eq_two.mp c
  have ord : ∃ l h, l < h ∧ Icc u j ∩ A = {l,h} := by
    rcases lt_or_gt_of_ne ne with ab|ab
    · exact ⟨a,b,ab,e⟩
    · exact ⟨b,a,ab,e.trans (pair_comm _ _)⟩
  obtain ⟨x,y,lt,d⟩ := ord
  have hx : x ∈ Icc u j ∩ A := by simp [d]
  have hy : y ∈ Icc u j ∩ A := by simp [d]
  rw [mem_inter,mem_Icc] at hx hy
  refine ⟨x,y,⟨lt,hx.2,hy.2,?_⟩,?_⟩
  · intro z hz
    by_cases m : z ∈ Icc u j
    · have q := mem_inter.mpr ⟨m,hz⟩
      rw [d,mem_insert,mem_singleton] at q
      omega
    · rw [mem_Icc] at m
      omega
  · simpa [d,lt.ne] using s

end Greedy.Upper
