module

public import FollowUp.BandData.Counts

/-!
# Boundary errors 26 to 40

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

theorem edge25_26 : Edge b25 b26 13400100 :=
  edge_of_check (n := 15360) (f := 14) (ga := 14) (ua := 0) (gd := 14) (ud := 0)
    size25 size26 (by decide +kernel)

theorem join26 : Between b25 b26 13407030 :=
  edge25_26.meeting (by decide)

theorem edge26_27 : Edge b26 b27 84344400 :=
  edge_of_check (n := 15360) (f := 14) (ga := 14) (ua := 0) (gd := 14) (ud := 0)
    size26 size27 (by decide +kernel)

theorem join27 : Between b26 b27 84369600 :=
  edge26_27.meeting (by decide)

theorem edge27_28 : Edge b27 b28 57374730 :=
  edge_of_check (n := 15360) (f := 14) (ga := 14) (ua := 0) (gd := 8) (ud := 7)
    size27 size28 (by decide +kernel)

theorem join28 : Between b27 b28 57374730 :=
  edge27_28.meeting (by decide)

theorem edge28_29 : Edge b28 b29 30844800 :=
  edge_of_check (n := 192) (f := 8) (ga := 8) (ua := 0) (gd := 2) (ud := 6)
    size28 size29 (by decide +kernel)

theorem join29 : Between b28 b29 34020000 :=
  edge28_29.meeting (by decide)

theorem edge29_30 : Edge b29 b30 7257600 :=
  edge_of_check (n := 12) (f := 4) (ga := 2) (ua := 2) (gd := 2) (ud := 2)
    size29 size30 (by decide +kernel)

theorem join30 : Between b29 b30 7257600 :=
  edge29_30.meeting (by decide)

theorem edge30_31 : Edge b30 b31 30675400 :=
  edge_of_check (n := 6912) (f := 13) (ga := 2) (ua := 12) (gd := 13) (ud := 0)
    size30 size31 (by decide +kernel)

theorem join31 : Between b30 b31 30675400 :=
  edge30_31.meeting (by decide)

theorem edge31_32 : Edge b31 b32 49109200 :=
  edge_of_check (n := 6912) (f := 13) (ga := 13) (ua := 0) (gd := 4) (ud := 9)
    size31 size32 (by decide +kernel)

theorem join32 : Between b31 b32 49109200 :=
  edge31_32.meeting (by decide)

theorem edge32_33 : Edge b32 b33 19353600 :=
  edge_of_check (n := 32) (f := 5) (ga := 4) (ua := 1) (gd := 5) (ud := 0)
    size32 size33 (by decide +kernel)

theorem join33 : Between b32 b33 19353600 :=
  edge32_33.meeting (by decide)

theorem edge33_34 : Edge b33 b34 73610880 :=
  edge_of_check (n := 23040) (f := 15) (ga := 5) (ua := 10) (gd := 15) (ud := 0)
    size33 size34 (by decide +kernel)

theorem join34 : Between b33 b34 73704960 :=
  edge33_34.meeting (by decide)

theorem edge34_35 : Edge b34 b35 76608000 :=
  edge_of_check (n := 23040) (f := 15) (ga := 15) (ua := 0) (gd := 15) (ud := 0)
    size34 size35 (by decide +kernel)

theorem join35 : Between b34 b35 76994400 :=
  edge34_35.meeting (by decide)

theorem edge35_36 : Edge b35 b36 31977960 :=
  edge_of_check (n := 23040) (f := 15) (ga := 15) (ua := 0) (gd := 15) (ud := 0)
    size35 size36 (by decide +kernel)

theorem join36 : Between b35 b36 31977960 :=
  edge35_36.meeting (by decide)

theorem edge36_37 : Edge b36 b37 22822800 :=
  edge_of_check (n := 23040) (f := 15) (ga := 15) (ua := 0) (gd := 15) (ud := 0)
    size36 size37 (by decide +kernel)

theorem join37 : Between b36 b37 22822800 :=
  edge36_37.meeting (by decide)

theorem edge37_38 : Edge b37 b38 130562220 :=
  edge_of_check (n := 161280) (f := 18) (ga := 15) (ua := 3) (gd := 16) (ud := 2)
    size37 size38 (by decide +kernel)

theorem join38 : Between b37 b38 130562220 :=
  edge37_38.meeting (by decide)

theorem edge38_39 : Edge b38 b39 68654400 :=
  edge_of_check (n := 40320) (f := 16) (ga := 16) (ua := 0) (gd := 1) (ud := 15)
    size38 size39 (by decide +kernel)

theorem join39 : Between b38 b39 68845440 :=
  edge38_39.meeting (by decide)

theorem edge39_40 : Edge b39 b40 253959300 :=
  edge_of_check (n := 9216) (f := 14) (ga := 1) (ua := 13) (gd := 14) (ud := 0)
    size39 size40 (by decide +kernel)

theorem join40 : Between b39 b40 256898250 :=
  edge39_40.meeting (by decide)

end Greedy.Bands.Data
