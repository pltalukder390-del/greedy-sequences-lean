module

public import FollowUp.SaturationCount

/-!
# Equality in every constituent capacity of a critical covering
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def portion (M : ℤ) (F : Form) : ℕ := (M/F.slope).toNat

def load (M : ℤ) (L : List Form) : ℕ := (L.map (portion M)).sum

def Common (L : List Form) (M : ℤ) : Prop :=
  ∀ F ∈ L, Positive F ∧ F.slope ∣ M

structure Critical (L : List Form) (M : ℤ) : Prop where
  pos : 0 < M
  rules : Common L M
  total : load M L = M.toNat

def Covered (L : List Form) (a : ℕ → ℤ) (x y : ℤ) : Prop :=
  ∀ z, x ≤ z → z < y → Marked L a z

noncomputable def allSites (L : List Form) (a : ℕ → ℤ) (x y : ℤ) : Finset ℤ := by
  classical
  exact (Ico x y).filter (Marked L a)

variable {F : Form} {L : List Form} {a : ℕ → ℤ} {x y z t M : ℤ}

theorem all_iff : z ∈ allSites L a x y ↔ x ≤ z ∧ z < y ∧ Marked L a z := by
  classical
  simp [allSites,and_assoc]

theorem all_cons : allSites (F::L) a x y = sites F a x y ∪ allSites L a x y := by
  ext z
  simp only [all_iff,site_iff,mem_union,marked_cons]
  tauto

theorem portion_mul (m : 0 < M) (p : Positive F) (d : F.slope ∣ M) :
    (portion M F : ℤ)*F.slope = M := by
  have s := p.large
  rw [portion,Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))]
  exact Int.ediv_mul_cancel d

theorem Common.tail (h : Common (F::L) M) : Common L M :=
  fun G g => h G (List.mem_cons_of_mem _ g)

theorem capacity_M (m : 0 < M) (p : Positive F) (d : F.slope ∣ M)
    (inc : StrictMono a) (x : ℤ) :
    (sites F a x (x+M)).card ≤ portion M F := by
  have t := capacity p inc x (portion M F)
  rwa [portion_mul m p d] at t

theorem total_bound (m : 0 < M) (c : Common L M) (inc : StrictMono a) (x : ℤ) :
    (allSites L a x (x+M)).card ≤ load M L := by
  induction L with
  | nil =>
    have empty : allSites [] a x (x+M) = ∅ := by ext; simp [all_iff,Marked]
    rw [empty,card_empty]
    exact Nat.zero_le _
  | cons F L ih =>
    obtain ⟨p,d⟩ := c F List.mem_cons_self
    rw [all_cons]
    change _ ≤ portion M F + load M L
    exact (card_union_le _ _).trans (Nat.add_le_add (capacity_M m p d inc x) (ih c.tail))

theorem full_each (m : 0 < M) (c : Common L M) (inc : StrictMono a)
    (full : (allSites L a x (x+M)).card = load M L) (f : F ∈ L) :
    (sites F a x (x+M)).card = portion M F := by
  induction L with
  | nil => simp at f
  | cons G L ih =>
    obtain ⟨p,d⟩ := c G List.mem_cons_self
    rw [all_cons] at full
    change _ = portion M G + load M L at full
    have cap := capacity_M m p d inc x
    have tail := total_bound m c.tail inc x
    have un := card_union_le (sites G a x (x+M)) (allSites L a x (x+M))
    rcases List.mem_cons.mp f with rfl|g
    · omega
    exact ih c.tail (by omega) g

theorem Covered.whole (w : Covered L a x y) : allSites L a x y = Ico x y := by
  ext z
  rw [all_iff,mem_Ico]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,w z h.1 h.2⟩⟩

theorem Critical.full (c : Critical L M) (inc : StrictMono a)
    (w : Covered L a x (x+M)) (f : F ∈ L) :
    (sites F a x (x+M)).card = portion M F := by
  apply full_each c.pos c.rules inc _ f
  rw [w.whole,Int.card_Ico,c.total,add_sub_cancel_left]

end Greedy.Saturation
