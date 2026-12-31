module

public import FollowUp.BandData.Table
public import FollowUp.BandChain

/-!
# Checked cardinalities of all residue sets

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

theorem size00 : Counted emptyRow :=
  counted_of_check (g := 0) (by decide +kernel)

theorem size01 : Counted b01 :=
  counted_of_check (g := 12) (by decide +kernel)

theorem size02 : Counted b02 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size03 : Counted b03 :=
  counted_of_check (g := 12) (by decide +kernel)

theorem size04 : Counted b04 :=
  counted_of_check (g := 8) (by decide +kernel)

theorem size05 : Counted b05 :=
  counted_of_check (g := 13) (by decide +kernel)

theorem size06 : Counted b06 :=
  counted_of_check (g := 10) (by decide +kernel)

theorem size07 : Counted b07 :=
  counted_of_check (g := 9) (by decide +kernel)

theorem size08 : Counted b08 :=
  counted_of_check (g := 8) (by decide +kernel)

theorem size09 : Counted b09 :=
  counted_of_check (g := 13) (by decide +kernel)

theorem size10 : Counted b10 :=
  counted_of_check (g := 7) (by decide +kernel)

theorem size11 : Counted b11 :=
  counted_of_check (g := 12) (by decide +kernel)

theorem size12 : Counted b12 :=
  counted_of_check (g := 8) (by decide +kernel)

theorem size13 : Counted b13 :=
  counted_of_check (g := 9) (by decide +kernel)

theorem size14 : Counted b14 :=
  counted_of_check (g := 7) (by decide +kernel)

theorem size15 : Counted b15 :=
  counted_of_check (g := 3) (by decide +kernel)

theorem size16 : Counted b16 :=
  counted_of_check (g := 4) (by decide +kernel)

theorem size17 : Counted b17 :=
  counted_of_check (g := 0) (by decide +kernel)

theorem size18 : Counted b18 :=
  counted_of_check (g := 13) (by decide +kernel)

theorem size19 : Counted b19 :=
  counted_of_check (g := 13) (by decide +kernel)

theorem size20 : Counted b20 :=
  counted_of_check (g := 13) (by decide +kernel)

theorem size21 : Counted b21 :=
  counted_of_check (g := 9) (by decide +kernel)

theorem size22 : Counted b22 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size23 : Counted b23 :=
  counted_of_check (g := 11) (by decide +kernel)

theorem size24 : Counted b24 :=
  counted_of_check (g := 16) (by decide +kernel)

theorem size25 : Counted b25 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size26 : Counted b26 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size27 : Counted b27 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size28 : Counted b28 :=
  counted_of_check (g := 8) (by decide +kernel)

theorem size29 : Counted b29 :=
  counted_of_check (g := 2) (by decide +kernel)

theorem size30 : Counted b30 :=
  counted_of_check (g := 2) (by decide +kernel)

theorem size31 : Counted b31 :=
  counted_of_check (g := 13) (by decide +kernel)

theorem size32 : Counted b32 :=
  counted_of_check (g := 4) (by decide +kernel)

theorem size33 : Counted b33 :=
  counted_of_check (g := 5) (by decide +kernel)

theorem size34 : Counted b34 :=
  counted_of_check (g := 15) (by decide +kernel)

theorem size35 : Counted b35 :=
  counted_of_check (g := 15) (by decide +kernel)

theorem size36 : Counted b36 :=
  counted_of_check (g := 15) (by decide +kernel)

theorem size37 : Counted b37 :=
  counted_of_check (g := 15) (by decide +kernel)

theorem size38 : Counted b38 :=
  counted_of_check (g := 16) (by decide +kernel)

theorem size39 : Counted b39 :=
  counted_of_check (g := 1) (by decide +kernel)

theorem size40 : Counted b40 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size41 : Counted b41 :=
  counted_of_check (g := 16) (by decide +kernel)

theorem size42 : Counted b42 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size43 : Counted b43 :=
  counted_of_check (g := 10) (by decide +kernel)

theorem size44 : Counted b44 :=
  counted_of_check (g := 15) (by decide +kernel)

theorem size45 : Counted b45 :=
  counted_of_check (g := 12) (by decide +kernel)

theorem size46 : Counted b46 :=
  counted_of_check (g := 17) (by decide +kernel)

theorem size47 : Counted b47 :=
  counted_of_check (g := 15) (by decide +kernel)

theorem size48 : Counted b48 :=
  counted_of_check (g := 15) (by decide +kernel)

theorem size49 : Counted b49 :=
  counted_of_check (g := 15) (by decide +kernel)

theorem size50 : Counted b50 :=
  counted_of_check (g := 9) (by decide +kernel)

theorem size51 : Counted b51 :=
  counted_of_check (g := 5) (by decide +kernel)

theorem size52 : Counted b52 :=
  counted_of_check (g := 3) (by decide +kernel)

theorem size53 : Counted b53 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size54 : Counted b54 :=
  counted_of_check (g := 16) (by decide +kernel)

theorem size55 : Counted b55 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size56 : Counted b56 :=
  counted_of_check (g := 3) (by decide +kernel)

theorem size57 : Counted b57 :=
  counted_of_check (g := 15) (by decide +kernel)

theorem size58 : Counted b58 :=
  counted_of_check (g := 12) (by decide +kernel)

theorem size59 : Counted b59 :=
  counted_of_check (g := 11) (by decide +kernel)

theorem size60 : Counted b60 :=
  counted_of_check (g := 10) (by decide +kernel)

theorem size61 : Counted b61 :=
  counted_of_check (g := 16) (by decide +kernel)

theorem size62 : Counted b62 :=
  counted_of_check (g := 2) (by decide +kernel)

theorem size63 : Counted b63 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size64 : Counted b64 :=
  counted_of_check (g := 17) (by decide +kernel)

theorem size65 : Counted b65 :=
  counted_of_check (g := 14) (by decide +kernel)

theorem size66 : Counted b66 :=
  counted_of_check (g := 10) (by decide +kernel)

theorem size67 : Counted b67 :=
  counted_of_check (g := 16) (by decide +kernel)

theorem size68 : Counted b68 :=
  counted_of_check (g := 12) (by decide +kernel)

theorem size69 : Counted b69 :=
  counted_of_check (g := 18) (by decide +kernel)

theorem size70 : Counted b70 :=
  counted_of_check (g := 16) (by decide +kernel)

theorem size71 : Counted b71 :=
  counted_of_check (g := 16) (by decide +kernel)

theorem size72 : Counted b72 :=
  counted_of_check (g := 19) (by decide +kernel)

theorem size73 : Counted b73 :=
  counted_of_check (g := 17) (by decide +kernel)

theorem size74 : Counted b74 :=
  counted_of_check (g := 17) (by decide +kernel)

theorem size75 : Counted b75 :=
  counted_of_check (g := 11) (by decide +kernel)

theorem size76 : Counted b76 :=
  counted_of_check (g := 16) (by decide +kernel)

theorem size77 : Counted b77 :=
  counted_of_check (g := 2) (by decide +kernel)

end Greedy.Bands.Data
