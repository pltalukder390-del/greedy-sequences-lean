module

public import FollowUp.SplicePeak

/-!
# The finite optimum diverges without an external lower bound
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter

variable {P : Finset ℕ}

theorem valid_one : Valid {1} := by
  refine ⟨by simp [Positive],?_⟩
  intro i j len
  have h := card_le_card (show Icc i j ∩ ({1} : Finset ℕ) ⊆ {1} from inter_subset_right)
  simp only [card_singleton] at h
  omega

theorem band_free (d : ℕ) : ConsecutiveSumFree (Icc (d+1) (2*d)) := by
  intro m n k hs
  let W := Icc m n ∩ Icc (d+1) (2*d)
  have h : (∑ _ ∈ W, (d+1)) ≤ total W := by
    apply sum_le_sum
    intro x hx
    exact (mem_Icc.mp (mem_inter.mp hx).2).1
  rw [sum_const,smul_eq_mul] at h
  have lo := (Nat.mul_le_mul_right (d+1) k).trans h
  have hi : total W ≤ 2*d := (mem_Icc.mp hs).2
  omega

theorem band_mass {d : ℕ} (hd : 0 < d) : 1/2 ≤ recSum (Icc (d+1) (2*d)) := by
  have pd : (0:ℝ) < d := by exact_mod_cast hd
  calc
    (1:ℝ)/2 = ∑ _ ∈ Icc (d+1) (2*d), (1:ℝ)/(2*d) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show 2*d+1-(d+1)=d by omega]
      field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      obtain ⟨l,u⟩ := mem_Icc.mp ha
      exact div_le_div_of_nonneg_left (by norm_num)
        (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast u)

theorem total_mono {A B : Finset ℕ} (h : A ⊆ B) : total A ≤ total B :=
  sum_le_sum_of_subset h

theorem gain_one (v : Valid P) (p : 0 < total P) :
    ∃ C, Valid C ∧ P ⊆ C ∧ recSum P + 1/6 ≤ recSum C := by
  let d := total P + 1
  have big : ∀ b ∈ Icc (d+1) (2*d), total P+1 < b :=
    fun _ hb => (mem_Icc.mp hb).1
  obtain ⟨C,st⟩ := splice v p (band_free d) big
  have h := st.saved.mass (st.reserve_nonneg p)
  have l := band_mass (d:=d) (by dsimp [d];omega)
  exact ⟨C,st.valid,st.old, by linarith only [h,l]⟩

theorem high_mass (k : ℕ) :
    ∃ A, Valid A ∧ 0 < total A ∧ (k:ℝ)/6 ≤ recSum A := by
  induction k with
  | zero => exact ⟨{1},valid_one,by simp [total],by simpa using recSum_nonneg {1}⟩
  | succ k ih =>
    obtain ⟨A,va,p,h⟩ := ih
    obtain ⟨C,vc,s,c⟩ := gain_one va p
    refine ⟨C,vc,p.trans_le (total_mono s),?_⟩
    push_cast
    linarith only [h,c]

theorem peak_top : Tendsto peak atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro r
  obtain ⟨k,hk⟩ := exists_nat_ge (6*r)
  obtain ⟨A,v,_,h⟩ := high_mass k
  have sub : A ⊆ Icc 1 (total A) :=
    fun a ha => mem_Icc.mpr ⟨v.pos a ha,member_le_total ha⟩
  have m := recSum_le_peak sub v.free
  exact ⟨total A,fun _ le => le_trans (by linarith only [hk,h,m]) (peak_mono le)⟩

end Greedy.Splice
