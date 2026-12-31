module

public import FollowUp.HarmonicPoint
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing the injected four-sum charges
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

def zsum (f : ℕ → ℤ) (N : ℕ) : ℤ := ∑ n ∈ Ioc 0 N, f n

theorem zsum_add (f g : ℕ → ℤ) (N : ℕ) :
    zsum (fun n => f n + g n) N = zsum f N + zsum g N := by
  simp only [zsum,sum_add_distrib]

theorem zsum_sub (f g : ℕ → ℤ) (N : ℕ) :
    zsum (fun n => f n - g n) N = zsum f N - zsum g N := by
  simp only [zsum,sum_sub_distrib]

theorem zsum_mul (c : ℤ) (f : ℕ → ℤ) (N : ℕ) :
    zsum (fun n => c * f n) N = c * zsum f N := by
  simp only [zsum,mul_sum]

theorem zsum_move (f : ℕ → ℤ) (N : ℕ) :
    zsum (fun n => f n - f (n+1)) N = f 1 - f (N+1) := by
  unfold zsum
  induction N with
  | zero => simp
  | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le n),ih]; omega

theorem zsum_extend {f : ℕ → ℤ} {B : ℤ} (h : ∀ n, f n ≤ B) (N w : ℕ) :
    zsum f (N+w) ≤ zsum f N + w * B := by
  unfold zsum
  rw [← sum_Ioc_consecutive _ (Nat.zero_le N) (Nat.le_add_right N w)]
  apply add_le_add_right
  calc
    _ ≤ ∑ _n ∈ Ioc N (N+w), B := sum_le_sum (fun n _ => h n)
    _ = w * B := by simp [Nat.card_Ioc]

variable {d : Sheet} {b : Margin} {a : Stream}

theorem fee_nonneg (ok : Sound d b) (hf : a.Free) (y j : ℕ) (hj : j < d.w) :
    0 ≤ d.available a y j :=
  ((actual ok hf (by decide : 2=2 ∨ 2=3) y).2.2.1 rfl).1 j (mem_range.mpr hj)

theorem room_upper (ok : Sound d b) (hf : a.Free) (y : ℕ) : d.room a y ≤ b.C :=
  ((actual ok hf (by decide : 2=2 ∨ 2=3) y).2.2.1 rfl).2

theorem charge_bound (ok : Sound d b) (hf : a.Free) (N : ℕ) :
    zsum (d.demand a) N ≤ zsum (d.room a) (2*N) + d.w * b.C := by
  let T := (Ioc 0 N).sigma (fun n => events a n d.w)
  let f : (Σ _ : ℕ, Report) → ℕ × ℕ := fun t => (target t.1 t.2,place t.2)
  let Z := Ioc 0 (2*N+d.w) ×ˢ range d.w
  let v : ℕ × ℕ → ℤ := fun t => d.available a t.1 t.2
  have sub : T.image f ⊆ Z := by
    intro x hx
    obtain ⟨⟨n,p⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨l,hp⟩ := mem_sigma.mp h
    obtain ⟨ln,un⟩ := mem_Ioc.mp l
    obtain ⟨_,lt,_,j,_⟩ := mem_reports.mp hp
    change 0 < n at ln
    change n ≤ N at un
    change p.2 < d.w at lt
    exact mem_product.mpr ⟨mem_Ioc.mpr (show 0 < 2*n+p.2 ∧ 2*n+p.2 ≤ 2*N+d.w by omega),
      mem_range.mpr j⟩
  have inj : Set.InjOn f T := by
    rintro ⟨n,p⟩ hp ⟨m,q⟩ hq e
    obtain ⟨e₁,e₂⟩ := event_injective (mem_sigma.mp hp).2 (mem_sigma.mp hq).2
      (congrArg Prod.fst e) (congrArg Prod.snd e)
    change n=m at e₁
    change p=q at e₂
    subst m q
    rfl
  calc
    _ = ∑ x ∈ T.image f, v x := by
      rw [sum_image inj]
      unfold T
      rw [sum_sigma]
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro p hp
      exact precise_value hf hp
    _ ≤ ∑ x ∈ Z, v x := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro x hx _
      exact fee_nonneg ok hf _ _ (mem_range.mp (mem_product.mp hx).2)
    _ = zsum (d.room a) (2*N+d.w) := sum_product _ _ v
    _ ≤ _ := zsum_extend (room_upper ok hf) _ _

end Greedy.Harmonic
