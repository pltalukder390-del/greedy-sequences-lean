module

public import FollowUp.BandData.Counts

/-!
# Boundary errors 1 to 25

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

theorem edge00_01 : Edge emptyRow b01 20046600 :=
  edge_of_check (n := 2304) (f := 12) (ga := 0) (ua := 12) (gd := 12) (ud := 0)
    size00 size01 (by decide +kernel)

theorem join01 : Between emptyRow b01 20361600 :=
  edge00_01.entry

theorem edge01_02 : Edge b01 b02 34236720 :=
  edge_of_check (n := 11520) (f := 14) (ga := 12) (ua := 3) (gd := 14) (ud := 0)
    size01 size02 (by decide +kernel)

theorem join02 : Between b01 b02 34268640 :=
  edge01_02.meeting (by decide)

theorem edge02_03 : Edge b02 b03 24864000 :=
  edge_of_check (n := 11520) (f := 14) (ga := 14) (ua := 0) (gd := 12) (ud := 3)
    size02 size03 (by decide +kernel)

theorem join03 : Between b02 b03 24882480 :=
  edge02_03.meeting (by decide)

theorem edge03_04 : Edge b03 b04 53919600 :=
  edge_of_check (n := 2304) (f := 12) (ga := 12) (ua := 0) (gd := 8) (ud := 4)
    size03 size04 (by decide +kernel)

theorem join04 : Between b03 b04 54024600 :=
  edge03_04.meeting (by decide)

theorem edge04_05 : Edge b04 b05 37104480 :=
  edge_of_check (n := 5760) (f := 13) (ga := 8) (ua := 6) (gd := 13) (ud := 0)
    size04 size05 (by decide +kernel)

theorem join05 : Between b04 b05 37104480 :=
  edge04_05.meeting (by decide)

theorem edge05_06 : Edge b05 b06 55480320 :=
  edge_of_check (n := 5760) (f := 13) (ga := 13) (ua := 0) (gd := 10) (ud := 4)
    size05 size06 (by decide +kernel)

theorem join06 : Between b05 b06 55480320 :=
  edge05_06.meeting (by decide)

theorem edge06_07 : Edge b06 b07 14028000 :=
  edge_of_check (n := 576) (f := 10) (ga := 10) (ua := 0) (gd := 9) (ud := 1)
    size06 size07 (by decide +kernel)

theorem join07 : Between b06 b07 14028000 :=
  edge06_07.meeting (by decide)

theorem edge07_08 : Edge b07 b08 9475200 :=
  edge_of_check (n := 576) (f := 10) (ga := 9) (ua := 1) (gd := 8) (ud := 2)
    size07 size08 (by decide +kernel)

theorem join08 : Between b07 b08 9542400 :=
  edge07_08.meeting (by decide)

theorem edge08_09 : Edge b08 b09 58312800 :=
  edge_of_check (n := 7680) (f := 13) (ga := 8) (ua := 6) (gd := 13) (ud := 0)
    size08 size09 (by decide +kernel)

theorem join09 : Between b08 b09 58905000 :=
  edge08_09.meeting (by decide)

theorem edge09_10 : Edge b09 b10 103912200 :=
  edge_of_check (n := 7680) (f := 13) (ga := 13) (ua := 0) (gd := 7) (ud := 7)
    size09 size10 (by decide +kernel)

theorem join10 : Between b09 b10 104025600 :=
  edge09_10.meeting (by decide)

theorem edge10_00 : Edge b10 emptyRow 0 :=
  edge_of_check (n := 96) (f := 7) (ga := 7) (ua := 0) (gd := 0) (ud := 7)
    size10 size00 (by decide +kernel)

theorem edge00_11 : Edge emptyRow b11 29030400 :=
  edge_of_check (n := 3072) (f := 12) (ga := 0) (ua := 12) (gd := 12) (ud := 0)
    size00 size11 (by decide +kernel)

theorem join11 : Between b10 b11 31651200 :=
  Between.gap edge10_00.exit edge00_11.entry

theorem edge11_12 : Edge b11 b12 161683200 :=
  edge_of_check (n := 3072) (f := 12) (ga := 12) (ua := 0) (gd := 8) (ud := 4)
    size11 size12 (by decide +kernel)

theorem join12 : Between b11 b12 161884800 :=
  edge11_12.meeting (by decide)

theorem edge12_13 : Edge b12 b13 53524800 :=
  edge_of_check (n := 384) (f := 9) (ga := 8) (ua := 1) (gd := 9) (ud := 0)
    size12 size13 (by decide +kernel)

theorem join13 : Between b12 b13 53524800 :=
  edge12_13.meeting (by decide)

theorem edge13_14 : Edge b13 b14 30492000 :=
  edge_of_check (n := 384) (f := 9) (ga := 9) (ua := 0) (gd := 7) (ud := 2)
    size13 size14 (by decide +kernel)

theorem join14 : Between b13 b14 33642000 :=
  edge13_14.meeting (by decide)

theorem edge14_15 : Edge b14 b15 29710800 :=
  edge_of_check (n := 128) (f := 7) (ga := 7) (ua := 0) (gd := 3) (ud := 4)
    size14 size15 (by decide +kernel)

theorem join15 : Between b14 b15 30088800 :=
  edge14_15.meeting (by decide)

theorem edge15_16 : Edge b15 b16 0 :=
  edge_of_check (n := 16) (f := 4) (ga := 3) (ua := 1) (gd := 4) (ud := 0)
    size15 size16 (by decide +kernel)

theorem join16 : Between b15 b16 0 :=
  edge15_16.meeting (by decide)

theorem edge16_17 : Edge b16 b17 7257600 :=
  edge_of_check (n := 16) (f := 4) (ga := 4) (ua := 0) (gd := 0) (ud := 4)
    size16 size17 (by decide +kernel)

theorem join17 : Between b16 b17 10886400 :=
  edge16_17.meeting (by decide)

theorem edge17_18 : Edge b17 b18 108259200 :=
  edge_of_check (n := 4608) (f := 13) (ga := 0) (ua := 13) (gd := 13) (ud := 0)
    size17 size18 (by decide +kernel)

theorem join18 : Between b17 b18 108259200 :=
  edge17_18.meeting (by decide)

theorem edge18_19 : Edge b18 b19 109145400 :=
  edge_of_check (n := 4608) (f := 13) (ga := 13) (ua := 0) (gd := 13) (ud := 0)
    size18 size19 (by decide +kernel)

theorem join19 : Between b18 b19 109166400 :=
  edge18_19.meeting (by decide)

theorem edge19_20 : Edge b19 b20 34072500 :=
  edge_of_check (n := 4608) (f := 13) (ga := 13) (ua := 0) (gd := 13) (ud := 0)
    size19 size20 (by decide +kernel)

theorem join20 : Between b19 b20 34095600 :=
  edge19_20.meeting (by decide)

theorem edge20_21 : Edge b20 b21 251533800 :=
  edge_of_check (n := 4608) (f := 13) (ga := 13) (ua := 0) (gd := 9) (ud := 4)
    size20 size21 (by decide +kernel)

theorem join21 : Between b20 b21 251533800 :=
  edge20_21.meeting (by decide)

theorem edge21_22 : Edge b21 b22 124723200 :=
  edge_of_check (n := 11520) (f := 14) (ga := 9) (ua := 6) (gd := 14) (ud := 0)
    size21 size22 (by decide +kernel)

theorem join22 : Between b21 b22 124992000 :=
  edge21_22.meeting (by decide)

theorem edge22_23 : Edge b22 b23 170402400 :=
  edge_of_check (n := 11520) (f := 14) (ga := 14) (ua := 0) (gd := 11) (ud := 4)
    size22 size23 (by decide +kernel)

theorem join23 : Between b22 b23 170402400 :=
  edge22_23.meeting (by decide)

theorem edge23_24 : Edge b23 b24 294804930 :=
  edge_of_check (n := 46080) (f := 16) (ga := 11) (ua := 6) (gd := 16) (ud := 0)
    size23 size24 (by decide +kernel)

theorem join24 : Between b23 b24 295031520 :=
  edge23_24.meeting (by decide)

theorem edge24_25 : Edge b24 b25 371993790 :=
  edge_of_check (n := 46080) (f := 16) (ga := 16) (ua := 0) (gd := 14) (ud := 2)
    size24 size25 (by decide +kernel)

theorem join25 : Between b24 b25 373005780 :=
  edge24_25.meeting (by decide)

end Greedy.Bands.Data
