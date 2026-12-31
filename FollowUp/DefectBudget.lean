module

public import FollowUp.DefectStarts

/-!
# A weighted loss for a distinguished pair of rules
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

noncomputable def hits (F : Form) (a : ℕ → ℤ) (x y : ℤ) : ℤ := (sites F a x y).card
noncomputable def misses (F : Form) (a : ℕ → ℤ) (x y : ℤ) : ℤ := (vacant F a x y).card
noncomputable def joint (F G : Form) (a : ℕ → ℤ) (x y : ℤ) : ℤ :=
  (sites F a x y ∩ sites G a x y).card

noncomputable def loss (F G : Form) (a : ℕ → ℤ) (x y : ℤ) : ℤ :=
  misses F a x y + misses G a x y + joint F G a x y

def allowance (L : List Form) (M n : ℤ) : ℤ :=
  (load M L:ℤ)*(n-1) + M*L.length

variable {F G : Form} {L : List Form} {a : ℕ → ℤ} {x y M C : ℤ}

theorem allowance_cons (F : Form) (L : List Form) (M n : ℤ) :
    allowance (F::L) M n = (portion M F:ℤ)*(n-1)+M + allowance L M n := by
  simp only [allowance,load,List.map_cons,List.sum_cons,List.length_cons,
    Nat.cast_add,Nat.cast_one]
  ring

theorem one_budget (m : 0 < M) (p : Positive F) (div : F.slope ∣ M)
    (inc : StrictMono a) (l : x ≤ y) :
    (portion M F:ℤ)*misses F a x y + M*hits F a x y ≤
      (portion M F:ℤ)*(y-x-1)+M := by
  have eq := portion_mul m p div
  have t := mul_le_mul_of_nonneg_left (window_budget p inc l) (Int.natCast_nonneg (portion M F))
  unfold misses hits
  calc
    _ = (portion M F:ℤ)*((vacant F a x y).card+(sites F a x y).card*F.slope) := by
      rw [mul_add,mul_left_comm (portion M F:ℤ) ((sites F a x y).card:ℤ),eq,mul_comm M]
    _ ≤ _ := t
    _ = _ := by linarith only [eq]

theorem union_budget (m : 0 < M) (c : Common L M) (inc : StrictMono a)
    (l : x ≤ y) : M*(allSites L a x y).card ≤ allowance L M (y-x) := by
  induction L with
  | nil =>
    have empty : allSites [] a x y = ∅ := by ext; simp [all_iff,Marked]
    simp [empty,allowance,load]
  | cons F L ih =>
    obtain ⟨p,d⟩ := c F List.mem_cons_self
    have v := one_budget m p d inc l
    have nn : 0 ≤ (portion M F:ℤ)*misses F a x y := by unfold misses; positivity
    rw [all_cons,allowance_cons]
    have un := Int.ofNat_le.mpr (card_union_le (sites F a x y) (allSites L a x y))
    rw [Nat.cast_add] at un
    refine (mul_le_mul_of_nonneg_left un m.le).trans ?_
    rw [mul_add]
    exact add_le_add ((le_add_of_nonneg_left nn).trans v) (ih c.tail)

theorem union_count (F G : Form) (L : List Form) (a : ℕ → ℤ) (x y : ℤ) :
    ((allSites (F::G::L) a x y).card:ℤ)+joint F G a x y ≤
      hits F a x y+hits G a x y+(allSites L a x y).card := by
  rw [all_cons,all_cons,← union_assoc]
  have u := card_union_le (sites F a x y ∪ sites G a x y) (allSites L a x y)
  have s := card_union_add_card_inter (sites F a x y) (sites G a x y)
  unfold joint hits
  omega

theorem pair_budget (m : 0 < M) (c : Common (F::G::L) M)
    (inc : StrictMono a) (l : x ≤ y) :
    (portion M F:ℤ)*misses F a x y + (portion M G:ℤ)*misses G a x y +
      M*joint F G a x y + M*(allSites (F::G::L) a x y).card ≤
        allowance (F::G::L) M (y-x) := by
  obtain ⟨p,d⟩ := c F List.mem_cons_self
  obtain ⟨q,e⟩ := c.tail G List.mem_cons_self
  rw [allowance_cons,allowance_cons]
  have v := mul_le_mul_of_nonneg_left (union_count F G L a x y) m.le
  linarith only [v,one_budget m p d inc l,one_budget m q e inc l,
    union_budget m c.tail.tail inc l]


theorem scaled_budget (m : 0 < M) (c : Common (F::G::L) M)
    (inc : StrictMono a) (l : x ≤ y) (f : F.slope ≤ C) (g : G.slope ≤ C) :
    M*loss F G a x y + C*(M*(allSites (F::G::L) a x y).card) ≤
      C*allowance (F::G::L) M (y-x) := by
  obtain ⟨p,d⟩ := c F List.mem_cons_self
  obtain ⟨q,e⟩ := c.tail G List.mem_cons_self
  have u := p.large
  have t := mul_le_mul_of_nonneg_left (pair_budget m c inc l) (show 0 ≤ C by omega)
  have fn : 0 ≤ misses F a x y := by unfold misses; positivity
  have gn : 0 ≤ misses G a x y := by unfold misses; positivity
  have df := mul_le_mul_of_nonneg_left f (Int.natCast_nonneg (portion M F))
  have dg := mul_le_mul_of_nonneg_left g (Int.natCast_nonneg (portion M G))
  rw [portion_mul m p d] at df
  rw [portion_mul m q e] at dg
  have dj : M*joint F G a x y ≤ C*(M*joint F G a x y) := by
    apply le_mul_of_one_le_left
    · unfold joint; positivity
    omega
  unfold loss
  linarith only [t,dj,mul_le_mul_of_nonneg_right df fn,mul_le_mul_of_nonneg_right dg gn]

end Greedy.Defect
