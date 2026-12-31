module

public import FollowUp.SaturationData

/-!
# All remaining critical rows in the archived order, indexed from one
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def case6 : List Form := [two 2 4, two 1 2, two 1 1]

theorem verified6 : Verified case6 6 8 := by
  unfold case6
  apply checked236
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case9 : List Form := [two 3 3, two 1 2, two 1 1]

theorem verified9 : Verified case9 6 8 := by
  unfold case9
  apply checked236
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case12 : List Form := [two 4 2, two 1 2, two 1 1]

theorem verified12 : Verified case12 6 8 := by
  unfold case12
  apply checked236
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case17 : List Form := [two 1 1, two 1 3, two 2 2]

theorem verified17 : Verified case17 4 8 := by
  unfold case17
  apply checked244 (z := 3)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals first | decide +kernel | unfold Class; decide +kernel

def case20 : List Form := [two 1 1, two 1 3, two 3 1]

theorem verified20 : Verified case20 4 8 := by
  unfold case20
  apply checked244 (z := 3)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals first | decide +kernel | unfold Class; decide +kernel

def case42 : List Form := [two 2 4, two 2 1, two 1 1]

theorem verified42 : Verified case42 6 8 := by
  unfold case42
  apply checked236
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case45 : List Form := [two 3 3, two 2 1, two 1 1]

theorem verified45 : Verified case45 6 8 := by
  unfold case45
  apply checked236
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case48 : List Form := [two 4 2, two 2 1, two 1 1]

theorem verified48 : Verified case48 6 8 := by
  unfold case48
  apply checked236
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case53 : List Form := [two 1 1, two 3 1, two 2 2]

theorem verified53 : Verified case53 4 8 := by
  unfold case53
  apply checked244 (z := 1)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals first | decide +kernel | unfold Class; decide +kernel

def case590 : List Form := [three 2 0 1, three 1 1 2, three 1 0 3, two 4 2]

theorem verified590 : Verified case590 12 9 := by
  unfold case590
  apply checked3446
  · exact three_pos _ _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case642 : List Form := [three 2 0 1, three 3 0 1, three 1 0 3, two 4 2]

theorem verified642 : Verified case642 12 9 := by
  unfold case642
  apply checked3446
  · exact three_pos _ _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case748 : List Form := [three 1 1 1, two 1 3, three 2 1 1, two 3 3]

theorem verified748 : Verified case748 12 9 := by
  unfold case748
  apply checked3446
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case751 : List Form := [three 2 0 1, two 2 2, three 1 1 2, two 3 3]

theorem verified751 : Verified case751 12 9 := by
  unfold case751
  apply checked3446
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case801 : List Form := [two 1 1, two 3 1, three 1 0 3]

theorem verified801 : Verified case801 4 8 := by
  unfold case801
  apply checked244 (z := 1)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  all_goals first | decide +kernel | unfold Class; decide +kernel

def case831 : List Form := [two 2 4, three 1 1 1, three 1 0 1]

theorem verified831 : Verified case831 6 8 := by
  unfold case831
  apply checked236
  · exact three_pos _ _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case843 : List Form := [three 1 0 1, two 2 2, three 2 1 1]

theorem verified843 : Verified case843 4 8 := by
  unfold case843
  apply checked244 (z := 2)
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  all_goals first | decide +kernel | unfold Class; decide +kernel

def case844 : List Form := [two 2 4, three 1 0 2, two 1 1]

theorem verified844 : Verified case844 6 8 := by
  unfold case844
  apply checked236
  · exact two_pos _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

def case867 : List Form := [two 4 2, two 2 1, three 1 0 1]

theorem verified867 : Verified case867 6 8 := by
  unfold case867
  apply checked236
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

end Greedy.Saturation
