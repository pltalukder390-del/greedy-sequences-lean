module

public import FollowUp.BandData.Counts

/-!
# Boundary errors 58 to 65

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

theorem edge57_58 : Edge b57 b58 16402176 :=
  edge_of_check (n := 28800) (f := 15) (ga := 15) (ua := 0) (gd := 12) (ud := 4)
    size57 size58 (by decide +kernel)

theorem join58 : Between b57 b58 16407552 :=
  edge57_58.meeting (by decide)

theorem edge58_59 : Edge b58 b59 4495680 :=
  edge_of_check (n := 2880) (f := 12) (ga := 12) (ua := 0) (gd := 11) (ud := 1)
    size58 size59 (by decide +kernel)

theorem join59 : Between b58 b59 4495680 :=
  edge58_59.meeting (by decide)

theorem edge59_60 : Edge b59 b60 12307680 :=
  edge_of_check (n := 2880) (f := 12) (ga := 11) (ua := 1) (gd := 10) (ud := 2)
    size59 size60 (by decide +kernel)

theorem join60 : Between b59 b60 12311040 :=
  edge59_60.meeting (by decide)

theorem edge60_61 : Edge b60 b61 85878576 :=
  edge_of_check (n := 38400) (f := 16) (ga := 10) (ua := 6) (gd := 16) (ud := 0)
    size60 size61 (by decide +kernel)

theorem join61 : Between b60 b61 85878576 :=
  edge60_61.meeting (by decide)

theorem edge61_62 : Edge b61 b62 42978600 :=
  edge_of_check (n := 38400) (f := 16) (ga := 16) (ua := 0) (gd := 2) (ud := 14)
    size61 size62 (by decide +kernel)

theorem join62 : Between b61 b62 42993216 :=
  edge61_62.meeting (by decide)

theorem edge62_63 : Edge b62 b63 83212500 :=
  edge_of_check (n := 13824) (f := 14) (ga := 2) (ua := 13) (gd := 14) (ud := 0)
    size62 size63 (by decide +kernel)

theorem join63 : Between b62 b63 83500200 :=
  edge62_63.meeting (by decide)

theorem edge63_64 : Edge b63 b64 19789560 :=
  edge_of_check (n := 69120) (f := 17) (ga := 14) (ua := 3) (gd := 17) (ud := 0)
    size63 size64 (by decide +kernel)

theorem join64 : Between b63 b64 19789560 :=
  edge63_64.meeting (by decide)

theorem edge64_65 : Edge b64 b65 58065280 :=
  edge_of_check (n := 69120) (f := 17) (ga := 17) (ua := 0) (gd := 14) (ud := 3)
    size64 size65 (by decide +kernel)

theorem join65 : Between b64 b65 58067520 :=
  edge64_65.meeting (by decide)

end Greedy.Bands.Data
