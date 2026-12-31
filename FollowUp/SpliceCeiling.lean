module

public import FollowUp.SpliceStop

/-!
# Controlling the harmonic sum at every intermediate cutoff
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

variable {P B C : Finset ℕ} {n t b y z : ℕ}

noncomputable def part (A : Finset ℕ) (n : ℕ) : ℝ := recSum (Icc 1 n ∩ A)

theorem part_le (A : Finset ℕ) (n : ℕ) : part A n ≤ recSum A :=
  recSum_mono inter_subset_right

theorem part_mono (h : B ⊆ C) (n : ℕ) : part B n ≤ part C n :=
  recSum_mono (inter_subset_inter (Subset.refl _) h)

theorem part_insert (h : Below C y) (p : 0 < y) (l : y ≤ n) :
    part (insert y C) n = 1/(y:ℝ) + part C n := by
  have e : Icc 1 n ∩ insert y C = insert y (Icc 1 n ∩ C) := by
    ext x
    simp only [mem_inter,mem_insert,mem_Icc]
    by_cases hx : x = y
    · subst x
      exact iff_of_true ⟨⟨p,l⟩,Or.inl rfl⟩ (Or.inl rfl)
    simp [hx]
  rw [part,e,recSum_insert (show Below (Icc 1 n ∩ C) y from
    fun _ hx => h _ (mem_inter.mp hx).2)]
  rfl

theorem cut_insert_of_lt (h : n < y) : Icc 1 n ∩ insert y C = Icc 1 n ∩ C := by
  ext x
  rw [mem_inter,mem_insert,mem_inter,mem_Icc]
  constructor
  · exact fun u => ⟨u.1,u.2.resolve_left (by omega)⟩
  · exact fun u => ⟨u.1,Or.inr u.2⟩

theorem shift_cost (p : 1 < b) (l : 3*b ≤ y+1) (le : b ≤ t) :
    1/(y:ℝ)+1/(t:ℝ) ≤ 1/(b:ℝ)/3 + 1/((b-1:ℕ):ℝ) := by
  have q : (0:ℝ) < (b-1:ℕ) := by exact_mod_cast show 0 < b-1 by omega
  have a : (0:ℝ) < b := by exact_mod_cast show 0 < b by omega
  have h : (3:ℝ)*(b-1:ℕ) ≤ y := by exact_mod_cast show 3*(b-1) ≤ y by omega
  have ht : (b:ℝ) ≤ t := by exact_mod_cast le
  have g : ((b-1:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
  have u := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) q g
  have d : 1/(y:ℝ) ≤ 1/((b-1:ℕ):ℝ)/3 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by rw [mul_comm];exact h)
  have e : 1/(t:ℝ) ≤ 1/(b:ℝ) := div_le_div_of_nonneg_left (by norm_num) a ht
  linarith only [u,d,e]

structure CeilingCost (P B C : Finset ℕ) : Prop where
  starts : ∀ n, ¬(Icc 1 n ∩ C ⊆ P) → (Icc 1 n ∩ B).Nonempty
  price : ∀ n t : ℕ, 0 < t → (∀ x ∈ Icc 1 n ∩ B, x ≤ t) →
    part C n + 1/(t:ℝ) ≤ recSum P + part B n / 3 + 2

theorem ceiling_empty (P : Finset ℕ) : CeilingCost P ∅ P := by
  constructor
  · exact fun _ bad => (bad inter_subset_right).elim
  · intro n t pt _
    have a : (1:ℝ) ≤ t := by exact_mod_cast pt
    have e : 1/(t:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr a
    have u := part_le P n
    have v : (0:ℝ) ≤ part ∅ n := recSum_nonneg _
    linarith only [u,v,e]

theorem CeilingCost.add (c : CeilingCost P B C) (h : Below C y) (ht : Below B b)
    (pb : 1 < b) (by' : b ≤ y) (alt : C = P ∨ 3*b ≤ y+1) :
    CeilingCost P (insert b B) (insert y C) := by
  have j (n : ℕ) : Icc 1 n ∩ B ⊆ Icc 1 n ∩ insert b B :=
    inter_subset_inter (Subset.refl _) (subset_insert _ _)
  have hit (n : ℕ) (l : y ≤ n) : b ∈ Icc 1 n ∩ insert b B :=
    mem_inter.mpr ⟨mem_Icc.mpr ⟨pb.le,by'.trans l⟩,mem_insert_self _ _⟩
  constructor
  · intro n bad
    rcases le_or_gt y n with l|l
    · exact ⟨b,hit n l⟩
    · rw [cut_insert_of_lt l] at bad
      exact (c.starts n bad).mono (j n)
  intro n t pt le
  rcases lt_or_ge n y with l|l
  · have e : part (insert y C) n = part C n := congrArg recSum (cut_insert_of_lt l)
    rw [e]
    have w := c.price n t pt (fun a ha => le a (j n ha))
    have q := part_mono (subset_insert b B) n
    linarith only [q,w]
  have py : 0 < y := by omega
  rw [part_insert h py l]
  have tb := le _ (hit n l)
  rcases alt with rfl|lo
  · have a : (1:ℝ) ≤ t := by exact_mod_cast pt
    have d : (1:ℝ) ≤ y := by exact_mod_cast py
    have u : 1/(t:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr a
    have v : 1/(y:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr d
    have w : 0 ≤ part (insert b B) n := recSum_nonneg _
    linarith only [u,v,w,part_le C n]
  · have low : ∀ x ∈ Icc 1 n ∩ B, x ≤ b-1 := by
      intro x hx
      have := ht _ (mem_inter.mp hx).2
      omega
    have a := c.price n (b-1) (by omega) low
    rw [part_insert ht (by omega) (by omega)]
    linarith only [a,shift_cost pb lo tb]

theorem CeilingCost.bound (c : CeilingCost P B C) (n : ℕ) :
    part C n ≤ recSum P + part B n / 3 + 2 := by
  have b := c.price n (n+1) (by omega) (fun _ hx =>
    Nat.le.step (mem_Icc.mp (mem_inter.mp hx).1).2)
  exact le_trans (le_add_of_nonneg_right (by positivity)) b

theorem controlled_splice (v : Seed P) (free : ConsecutiveSumFree B)
    (large : ∀ b ∈ B, total P+1 < b) :
    ∃ C, Stage P B C ∧ CeilingCost P B C := by
  induction B using Finset.induction_on_max with
  | empty => exact ⟨P,stage_zero v.toValid,ceiling_empty P⟩
  | insert b B ht ih =>
    have big := large b (mem_insert_self _ _)
    rcases B.eq_empty_or_nonempty with rfl|ne
    · have high : Below P (3*b-total P) := by
        intro x hx
        have := member_le_total hx
        omega
      exact ⟨_,stage_first v.toValid v.positive big,
        (ceiling_empty P).add high ht (by omega) (by omega) (Or.inl rfl)⟩
    obtain ⟨C,st,c⟩ := ih (free_drop ht free) (fun x hx => large x (mem_insert_of_mem hx))
    obtain ⟨y,l,h,g⟩ := st.pick v.positive ne ht big free
    exact ⟨_,g,c.add h ht (by omega) (by omega) (Or.inr l)⟩

end Greedy.Splice
