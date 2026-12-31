module

public import FollowUp.EndpointSegment
public import Mathlib.Data.Finset.Powerset

/-!
# Finite initial and terminal conditions on sum patterns
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

abbrev Plot := ℕ → ℕ → Finset ℕ → ℤ

def plot (T : Array ℤ) : Plot :=
  fun k r V => Table.get T (((k-2)*6+r)*512+Table.code 2 V)

def floorScore (k : ℕ) : ℤ := if k=2 then 3300000000 else -80000000
def rate (k : ℕ) : ℤ := if k=2 then 2560000000 else 290000000
def slack (k : ℕ) : ℤ := if k=2 then 10000000000 else 1320000000

def terminal (d : Sheet) (k r : ℕ) (V : Finset ℕ) :=
  d.receive k r V + (if k=2 then d.capacity r ∅ V else 0)

def Rules (d : Sheet) (P : Plot) : Prop :=
  ∀ k ∈ ({2,3} : Finset ℕ), ∀ r ∈ range d.m, ∀ V ∈ (range d.w).powerset,
    (0 ∈ V → floorScore k ≤ d.send k r V) ∧
    (allowed d.w k ∅ V →
      0 ≤ P k r (pref d.w V) ∧ P k r (pref d.w V) ≤ slack k ∧
      terminal d k r V ≤ rate k + P k r (pref d.w V) - P k ((r+1)%d.m) (post d.w V))

instance (d : Sheet) (P : Plot) : Decidable (Rules d P) := by
  unfold Rules
  infer_instance

variable {d : Sheet} {P : Plot} {b : Margin} {a : Stream} {k : ℕ}

theorem base_mark (ok : Sound d b) (r : Rules d P) (a : Stream)
    (hk : k = 2 ∨ k = 3) (i : ℕ) :
    floorScore k ≤ d.incoming a k (a.series k i) := by
  have t := r k (by simpa using hk) _ (mem_range.mpr (Nat.mod_lt (a i) ok.phases))
    (clip a (a i) d.w) (mem_powerset.mpr (clip_sub _ _ _))
  exact (t.1 ((zero_clip ok.width).mpr ⟨i,rfl⟩)).trans (transmitted ok a hk i)

theorem pair_mark (ok : Sound d b) (r : Rules d P) (hf : a.Free) (n : ℕ) :
    3300000000 * hit (a.series 2) n ≤ d.g a n := by
  have pos : 0 ≤ d.room a n :=
    sum_nonneg fun j hj => fee_nonneg ok hf n j (mem_range.mp hj)
  unfold Sheet.g
  apply le_trans _ (le_add_of_nonneg_right pos)
  by_cases e : (a.series 2).has n
  · obtain ⟨i,rfl⟩ := e
    have v := base_mark ok r a (by decide : 2=2 ∨ 2=3) i
    have m : (a.series 2).has (a.series 2 i) := ⟨i,rfl⟩
    rw [hit,ite_eq_left m,mul_one]
    exact v
  · have eq := (zero_clip (a := a.series 2) (n := n) ok.width).not.mpr e
    simp [hit,e,Sheet.incoming,Sheet.receive,eq]

theorem g_nonneg (ok : Sound d b) (r : Rules d P) (hf : a.Free) (n : ℕ) :
    0 ≤ d.g a n := by
  apply le_trans _ (pair_mark ok r hf n)
  unfold hit
  split <;> decide

theorem h_nonneg (ok : Sound d b) (r : Rules d P) (a : Stream) (n : ℕ) :
    0 ≤ raised d a n := by
  unfold raised Sheet.h
  by_cases e : (a.series 3).has n
  · obtain ⟨i,rfl⟩ := e
    have v := base_mark ok r a (by decide : 3=2 ∨ 3=3) i
    change -80000000 ≤ d.incoming a 3 (a.series 3 i) at v
    omega
  · have eq := (zero_clip (a := a.series 3) (n := n) ok.width).not.mpr e
    simp [Sheet.incoming,Sheet.receive,eq]

theorem empty_allowed (hf : a.Free) (hk : k = 2 ∨ k = 3) (n w : ℕ) :
    allowed w k ∅ (clip (a.series k) n w) := by
  obtain ⟨_,s,_,l⟩ := real_word hf hk n w
  exact ⟨empty_subset _,s,disjoint_empty_left _,l⟩

theorem smaller (ok : Sound d b) (hf : a.Free) (n : ℕ) :
    d.room a n ≤ d.capacity (n%d.m) ∅ (clip (a.series 2) n d.w) := by
  have p := ok.test 2 (by decide) _ (Nat.mod_lt n ok.phases) _ _
    (empty_allowed hf (by decide : 2=2 ∨ 2=3) n d.w)
  unfold Sheet.room Sheet.capacity
  apply sum_le_sum
  intro j hj
  by_cases e : j ∈ clip a n d.w
  · rw [Sheet.hole,ite_eq_left (Or.inl e)]
    exact (p.2.2.1 rfl).1 j hj
  · simp [Sheet.hole,e]


noncomputable def potential (d : Sheet) (P : Plot) (a : Stream) (k n : ℕ) :=
  P k (n%d.m) (pref d.w (clip (a.series k) n d.w))

noncomputable def sample (d : Sheet) (a : Stream) (k n : ℕ) :=
  terminal d k (n%d.m) (clip (a.series k) n d.w)

theorem step_bound (ok : Sound d b) (r : Rules d P) (hf : a.Free)
    (k : ℕ) (hk : k = 2 ∨ k = 3) (n : ℕ) :
    0 ≤ potential d P a k n ∧ potential d P a k n ≤ slack k ∧
    sample d a k n ≤ rate k + potential d P a k n - potential d P a k (n+1) := by
  have t := r k (by simpa using hk) _ (mem_range.mpr (Nat.mod_lt n ok.phases))
    (clip (a.series k) n d.w) (mem_powerset.mpr (clip_sub _ _ _))
  have s := t.2 (empty_allowed hf hk n d.w)
  rw [next_view,Nat.mod_add_mod] at s
  exact s

theorem terminal_bound (ok : Sound d b) (r : Rules d P) (hf : a.Free)
    (hk : k = 2 ∨ k = 3) {x n : ℕ} (le : x ≤ n) :
    segment (sample d a k) x n ≤ ((n:ℤ)-x)*rate k + slack k := by
  let F := potential d P a k
  have sub (i : ℕ) : sample d a k i ≤ rate k + (F i - F (i+1)) := by
    rw [← add_sub_assoc]
    exact (step_bound ok r hf _ hk i).2.2
  have h : F (x+1) ≤ slack k := (step_bound ok r hf _ hk _).2.1
  have l : 0 ≤ F (n+1) := (step_bound ok r hf _ hk _).1
  calc
    _ ≤ segment (fun i => rate k + (F i - F (i+1))) x n :=
      sum_le_sum fun i _ => sub i
    _ = ((n:ℤ)-x)*rate k + (F (x+1) - F (n+1)) := by
      rw [seg_plus,seg_const le,seg_move F le]
    _ ≤ _ := by omega

theorem g_end (ok : Sound d b) (r : Rules d P) (hf : a.Free)
    {x n : ℕ} (le : x ≤ n) :
    segment (d.g a) x n ≤ ((n:ℤ)-x)*2560000000 + 10000000000 := by
  apply le_trans _ (terminal_bound ok r hf (by decide : 2=2 ∨ 2=3) le)
  unfold segment
  apply sum_le_sum
  intro i _
  exact add_le_add_right (smaller ok hf i) _

theorem h_end (ok : Sound d b) (r : Rules d P) (hf : a.Free)
    {x n : ℕ} (le : x ≤ n) :
    segment (raised d a) x n ≤ ((n:ℤ)-x)*370000000 + 1320000000 := by
  have e := terminal_bound ok r hf (by decide : 3=2 ∨ 3=3) le
  have eq : sample d a 3 = d.h a := by
    funext i
    simp [sample,terminal,Sheet.h,Sheet.incoming]
  rw [eq] at e
  norm_num only [rate,slack,show (3:ℕ) ≠ 2 by decide,ite_false] at e
  unfold raised
  rw [seg_plus,seg_const le]
  omega

end Greedy.Harmonic.EndPoint
