module

public import FollowUp.ThirdsRigidity
public import FollowUp.PeriodObstruction

/-!
# Exactly the entries having an eventual period of three

The two complete grids and the sample of sum-five partners use the
same endpoint notation. For sums three and four the general exclusion
in PeriodObstruction applies without any restriction on the lengths.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several

variable {a : ℕ → ℤ} {d e i j k : ℕ} {L : List ℕ}

theorem marked_head (d : ℕ) (L : List ℕ) : 0 < (marks d L).c 0 := by
  change (0:ℤ) < 1+(L.count 0 : ℤ)
  omega

theorem marked_period (hd : 0 < d) (ld : d ≤ 4) (he : 0 < e)
    (hl : ∀ i ∈ L, i ≤ e) (pos : 1 ≤ L.length) (lim : L.length ≤ 2 ∨ d ≠ 3)
    (h : Run (marks d []) (marks e L) a) :
    PeriodThree a ↔ Run (marks d []) (marks e L) seq := by
  have z : ∀ i ∈ ([] : List ℕ), i ≤ d := by simp
  have p := marked_slope he hl
  have s : (marks d []).slope=2 := by simp [marked_slope hd z]
  rw [period_iff h (marked_rule hd z) (marked_rule he hl)
        (marked_head ..) (marked_head ..) s ld (by omega)
        (by change _ ∨ d ≠ 3; omega)]
  exact ⟨fun e => e ▸ h,h.unique⟩

theorem periodic23 (p : (d,e,j) ∈ grid23) (h : Run (marks d []) (marks e [j]) a) :
    PeriodThree a ↔ (d,e,j) ∈ grid23.filter keep23 := by
  obtain ⟨hd,ld,he,_,hj⟩ := within23.mp p
  have l : ∀ n ∈ [j], n ≤ e := by simpa
  exact (marked_period hd ld he l (by simp) (Or.inl (by simp)) h).trans
    (membership23 p).symm

theorem periodic24 (p : (d,e,j,k) ∈ grid24) (h : Run (marks d []) (marks e [j,k]) a) :
    PeriodThree a ↔ (d,e,j,k) ∈ grid24.filter keep24 := by
  obtain ⟨hd,ld,he,_,hj,hk⟩ := within24.mp p
  have l : ∀ n ∈ [j,k], n ≤ e := by simp [hj.trans hk,hk]
  exact (marked_period hd ld he l (by simp) (Or.inl (by simp)) h).trans
    (membership24 p).symm

abbrev Row25 := ℕ × ℕ × ℕ × ℕ × ℕ

def sample25 : List Row25 :=
  [(2,2,0,0,0),(1,2,1,2,2),(2,2,0,2,2),(1,2,0,0,1),(1,1,0,0,0),
   (2,2,2,2,2),(2,2,0,1,2),(2,1,0,0,1),(1,2,1,1,2),(1,2,0,0,2)]

def keep25 (r : Row25) : Bool :=
  let (d,e,i,j,k) := r
  decide (d=1 ∧ 3 ∣ 1+sign e+(sign i+(sign j+sign k)))

theorem within25 (p : (d,e,i,j,k) ∈ sample25) :
    0 < d ∧ d ≤ 2 ∧ 0 < e ∧ e ≤ 2 ∧ i ≤ j ∧ j ≤ k ∧ k ≤ e := by
  simp [sample25] at p
  omega

theorem periodic25 (p : (d,e,i,j,k) ∈ sample25)
    (h : Run (marks d []) (marks e [i,j,k]) a) :
    PeriodThree a ↔ (d,e,i,j,k) ∈ sample25.filter keep25 := by
  obtain ⟨hd,ld,he,_,hi,hj,hk⟩ := within25 p
  have z : ∀ n ∈ ([] : List ℕ), n ≤ d := by simp
  have l : ∀ n ∈ [i,j,k], n ≤ e := by simp [hi.trans (hj.trans hk),hj.trans hk,hk]
  rw [marked_period hd (by omega) he l (by simp) (Or.inr (by omega)) h,
    criterion (marked_rule hd z) (marked_rule he l),marked_ones hd z,marked_ones he l,
    marked_alt he l]
  simp [List.mem_filter,p,keep25]

theorem scan25 : sample25.length = 10 ∧
    sample25.filter keep25 = [(1,2,1,2,2),(1,2,0,0,1),(1,1,0,0,0)] := by decide

theorem fourteen : (grid23.filter keep23).length + (grid24.filter keep24).length +
    (sample25.filter keep25).length = 14 := by
  rw [scan23.2,scan24.2,scan25.2]
  rfl

end Greedy.Thirds
