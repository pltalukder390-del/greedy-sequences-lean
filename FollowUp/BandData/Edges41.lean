module

public import FollowUp.BandData.Counts

/-!
# Boundary errors 41 to 48

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

theorem edge40_41 : Edge b40 b41 41418720 :=
  edge_of_check (n := 46080) (f := 16) (ga := 14) (ua := 3) (gd := 16) (ud := 0)
    size40 size41 (by decide +kernel)

theorem join41 : Between b40 b41 41418720 :=
  edge40_41.meeting (by decide)

theorem edge41_42 : Edge b41 b42 162091860 :=
  edge_of_check (n := 46080) (f := 16) (ga := 16) (ua := 0) (gd := 14) (ud := 3)
    size41 size42 (by decide +kernel)

theorem join42 : Between b41 b42 162091860 :=
  edge41_42.meeting (by decide)

theorem edge42_43 : Edge b42 b43 84999600 :=
  edge_of_check (n := 9216) (f := 14) (ga := 14) (ua := 0) (gd := 10) (ud := 4)
    size42 size43 (by decide +kernel)

theorem join43 : Between b42 b43 85222200 :=
  edge42_43.meeting (by decide)

theorem edge43_44 : Edge b43 b44 132914880 :=
  edge_of_check (n := 23040) (f := 15) (ga := 10) (ua := 6) (gd := 15) (ud := 0)
    size43 size44 (by decide +kernel)

theorem join44 : Between b43 b44 132914880 :=
  edge43_44.meeting (by decide)

theorem edge44_45 : Edge b44 b45 82262880 :=
  edge_of_check (n := 23040) (f := 15) (ga := 15) (ua := 0) (gd := 12) (ud := 4)
    size44 size45 (by decide +kernel)

theorem join45 : Between b44 b45 82320840 :=
  edge44_45.meeting (by decide)

theorem edge45_46 : Edge b45 b46 277133955 :=
  edge_of_check (n := 92160) (f := 17) (ga := 12) (ua := 6) (gd := 17) (ud := 0)
    size45 size46 (by decide +kernel)

theorem join46 : Between b45 b46 277133955 :=
  edge45_46.meeting (by decide)

theorem edge46_47 : Edge b46 b47 292126800 :=
  edge_of_check (n := 92160) (f := 17) (ga := 17) (ua := 0) (gd := 15) (ud := 2)
    size46 size47 (by decide +kernel)

theorem join47 : Between b46 b47 292126800 :=
  edge46_47.meeting (by decide)

theorem edge47_48 : Edge b47 b48 49918680 :=
  edge_of_check (n := 30720) (f := 15) (ga := 15) (ua := 0) (gd := 15) (ud := 0)
    size47 size48 (by decide +kernel)

theorem join48 : Between b47 b48 49918680 :=
  edge47_48.meeting (by decide)

end Greedy.Bands.Data
