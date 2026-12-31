module

public import FollowUp.BandData.Counts

/-!
# Boundary errors 66 to 71

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

theorem edge65_66 : Edge b65 b66 69226500 :=
  edge_of_check (n := 13824) (f := 14) (ga := 14) (ua := 0) (gd := 10) (ud := 4)
    size65 size66 (by decide +kernel)

theorem join66 : Between b65 b66 70015400 :=
  edge65_66.meeting (by decide)

theorem edge66_67 : Edge b66 b67 66769920 :=
  edge_of_check (n := 34560) (f := 16) (ga := 10) (ua := 6) (gd := 16) (ud := 0)
    size66 size67 (by decide +kernel)

theorem join67 : Between b66 b67 66769920 :=
  edge66_67.meeting (by decide)

theorem edge67_68 : Edge b67 b68 26736640 :=
  edge_of_check (n := 34560) (f := 16) (ga := 16) (ua := 0) (gd := 12) (ud := 4)
    size67 size68 (by decide +kernel)

theorem join68 : Between b67 b68 26741120 :=
  edge67_68.meeting (by decide)

theorem edge68_69 : Edge b68 b69 279512800 :=
  edge_of_check (n := 138240) (f := 18) (ga := 12) (ua := 6) (gd := 18) (ud := 0)
    size68 size69 (by decide +kernel)

theorem join69 : Between b68 b69 279512800 :=
  edge68_69.meeting (by decide)

theorem edge69_70 : Edge b69 b70 197286950 :=
  edge_of_check (n := 138240) (f := 18) (ga := 18) (ua := 0) (gd := 16) (ud := 2)
    size69 size70 (by decide +kernel)

theorem join70 : Between b69 b70 197286950 :=
  edge69_70.meeting (by decide)

theorem edge70_71 : Edge b70 b71 41159580 :=
  edge_of_check (n := 46080) (f := 16) (ga := 16) (ua := 0) (gd := 16) (ud := 0)
    size70 size71 (by decide +kernel)

theorem join71 : Between b70 b71 41159580 :=
  edge70_71.meeting (by decide)

end Greedy.Bands.Data
