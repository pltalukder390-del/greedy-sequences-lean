module

public import FollowUp.ThirdsForms

/-!
# The complete grids with sums (2,3) and (2,4)

A form of degree d has length d+1. Indices of additional units are
listed in nondecreasing order. The classifications do not require a
bound on the length. Finite lists at the end impose the published caps.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several

variable {d e j k : ℕ}

theorem pair23 (hd : 0 < d) (he : 0 < e) (hj : j ≤ e) :
    Run (marks d []) (marks e [j]) seq ↔ d=1 ∧ e%2=0 ∧ j%2=0 := by
  have z : ∀ i ∈ ([] : List ℕ), i ≤ d := by simp
  have l : ∀ i ∈ [j], i ≤ e := by simpa
  rw [criterion (marked_rule hd z) (marked_rule he l),
    marked_ones hd z,marked_ones he l,marked_alt he l]
  simp [sign]
  split_ifs <;> omega

theorem pair24 (hd : 0 < d) (he : 0 < e) (hj : j ≤ e) (hk : k ≤ e) :
    Run (marks d []) (marks e [j,k]) seq ↔ d=1 ∧ 1+sign e+sign j+sign k=0 := by
  have z : ∀ i ∈ ([] : List ℕ), i ≤ d := by simp
  have l : ∀ i ∈ [j,k], i ≤ e := by simp [hj,hk]
  rw [criterion (marked_rule hd z) (marked_rule he l),
    marked_ones hd z,marked_ones he l,marked_alt he l]
  simp [sign]
  split_ifs <;> omega

def grid23 : List (ℕ × ℕ × ℕ) :=
  (List.range' 1 4).flatMap fun d =>
    (List.range' 1 4).flatMap fun e =>
      (List.range (e+1)).map fun j => (d,e,j)

def grid24 : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range' 1 4).flatMap fun d =>
    (List.range' 1 3).flatMap fun e =>
      (List.range (e+1)).flatMap fun k =>
        (List.range (k+1)).map fun j => (d,e,j,k)

def keep23 (r : ℕ × ℕ × ℕ) : Bool :=
  decide (r.1=1 ∧ r.2.1%2=0 ∧ r.2.2%2=0)

def keep24 (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (r.1=1 ∧ 1+sign r.2.1+sign r.2.2.1+sign r.2.2.2=0)

theorem within23 : (d,e,j) ∈ grid23 ↔ 1 ≤ d ∧ d ≤ 4 ∧ 1 ≤ e ∧ e ≤ 4 ∧ j ≤ e := by
  simp [grid23,List.mem_range']
  constructor
  · rintro ⟨a,ha,b,hb,t⟩
    omega
  intro t
  exact ⟨d-1,by omega,e-1,by omega,by omega⟩

theorem within24 : (d,e,j,k) ∈ grid24 ↔ 1 ≤ d ∧ d ≤ 4 ∧ 1 ≤ e ∧ e ≤ 3 ∧ j ≤ k ∧ k ≤ e := by
  simp [grid24,List.mem_range']
  constructor
  · rintro ⟨a,ha,b,hb,t⟩
    omega
  intro t
  exact ⟨d-1,by omega,e-1,by omega,by omega⟩

theorem membership23 (h : (d,e,j) ∈ grid23) :
    (d,e,j) ∈ grid23.filter keep23 ↔ Run (marks d []) (marks e [j]) seq := by
  obtain ⟨hd,_,he,_,hj⟩ := within23.mp h
  simp [List.mem_filter,h,keep23,pair23 hd he hj]

theorem membership24 (h : (d,e,j,k) ∈ grid24) :
    (d,e,j,k) ∈ grid24.filter keep24 ↔ Run (marks d []) (marks e [j,k]) seq := by
  obtain ⟨hd,_,he,_,hj,hk⟩ := within24.mp h
  simp [List.mem_filter,h,keep24,pair24 hd he (hj.trans hk) hk]

set_option maxRecDepth 4000 in
theorem scan23 : grid23.length = 56 ∧
    grid23.filter keep23 = [(1,2,0),(1,2,2),(1,4,0),(1,4,2),(1,4,4)] := by decide

set_option maxRecDepth 4000 in
theorem scan24 : grid24.length = 76 ∧
    grid24.filter keep24 = [(1,1,0,1),(1,2,1,1),(1,3,0,1),(1,3,1,2),
      (1,3,0,3),(1,3,2,3)] := by decide

end Greedy.Thirds
