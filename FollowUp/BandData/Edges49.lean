module

public import FollowUp.BandData.Counts

/-!
# Boundary errors 49 to 57

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

theorem edge48_49 : Edge b48 b49 45394650 :=
  edge_of_check (n := 30720) (f := 15) (ga := 15) (ua := 0) (gd := 15) (ud := 0)
    size48 size49 (by decide +kernel)

theorem join49 : Between b48 b49 45394650 :=
  edge48_49.meeting (by decide)

theorem edge49_50 : Edge b49 b50 205863525 :=
  edge_of_check (n := 30720) (f := 15) (ga := 15) (ua := 0) (gd := 9) (ud := 7)
    size49 size50 (by decide +kernel)

theorem join50 : Between b49 b50 205906050 :=
  edge49_50.meeting (by decide)

theorem edge50_51 : Edge b50 b51 26535600 :=
  edge_of_check (n := 384) (f := 9) (ga := 9) (ua := 0) (gd := 5) (ud := 4)
    size50 size51 (by decide +kernel)

theorem join51 : Between b50 b51 26535600 :=
  edge50_51.meeting (by decide)

theorem edge51_52 : Edge b51 b52 0 :=
  edge_of_check (n := 24) (f := 5) (ga := 5) (ua := 0) (gd := 3) (ud := 2)
    size51 size52 (by decide +kernel)

theorem join52 : Between b51 b52 403200 :=
  edge51_52.meeting (by decide)

theorem edge52_53 : Edge b52 b53 39866400 :=
  edge_of_check (n := 11520) (f := 14) (ga := 3) (ua := 11) (gd := 14) (ud := 0)
    size52 size53 (by decide +kernel)

theorem join53 : Between b52 b53 39866400 :=
  edge52_53.meeting (by decide)

theorem edge53_54 : Edge b53 b54 23296392 :=
  edge_of_check (n := 57600) (f := 16) (ga := 14) (ua := 3) (gd := 16) (ud := 0)
    size53 size54 (by decide +kernel)

theorem join54 : Between b53 b54 23301936 :=
  edge53_54.meeting (by decide)

theorem edge54_55 : Edge b54 b55 25701984 :=
  edge_of_check (n := 57600) (f := 16) (ga := 16) (ua := 0) (gd := 14) (ud := 3)
    size54 size55 (by decide +kernel)

theorem join55 : Between b54 b55 25704000 :=
  edge54_55.meeting (by decide)

theorem edge55_56 : Edge b55 b56 6541080 :=
  edge_of_check (n := 11520) (f := 14) (ga := 14) (ua := 0) (gd := 3) (ud := 11)
    size55 size56 (by decide +kernel)

theorem join56 : Between b55 b56 6541920 :=
  edge55_56.meeting (by decide)

theorem edge56_57 : Edge b56 b57 45775296 :=
  edge_of_check (n := 28800) (f := 15) (ga := 3) (ua := 12) (gd := 15) (ud := 0)
    size56 size57 (by decide +kernel)

theorem join57 : Between b56 b57 46169760 :=
  edge56_57.meeting (by decide)

end Greedy.Bands.Data
