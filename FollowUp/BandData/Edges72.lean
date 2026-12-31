module

public import FollowUp.BandData.Counts

/-!
# Boundary errors 72 to 78

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

theorem edge71_72 : Edge b71 b72 53155440 :=
  edge_of_check (n := 322560) (f := 19) (ga := 16) (ua := 3) (gd := 19) (ud := 0)
    size71 size72 (by decide +kernel)

theorem join72 : Between b71 b72 53155440 :=
  edge71_72.meeting (by decide)

theorem edge72_73 : Edge b72 b73 206881020 :=
  edge_of_check (n := 322560) (f := 19) (ga := 19) (ua := 0) (gd := 17) (ud := 2)
    size72 size73 (by decide +kernel)

theorem join73 : Between b72 b73 206930430 :=
  edge72_73.meeting (by decide)

theorem edge73_74 : Edge b73 b74 102644880 :=
  edge_of_check (n := 80640) (f := 17) (ga := 17) (ua := 0) (gd := 17) (ud := 0)
    size73 size74 (by decide +kernel)

theorem join74 : Between b73 b74 102807720 :=
  edge73_74.meeting (by decide)

theorem edge74_75 : Edge b74 b75 39907200 :=
  edge_of_check (n := 80640) (f := 17) (ga := 17) (ua := 0) (gd := 11) (ud := 6)
    size74 size75 (by decide +kernel)

theorem join75 : Between b74 b75 39912000 :=
  edge74_75.meeting (by decide)

theorem edge75_76 : Edge b75 b76 11980800 :=
  edge_of_check (n := 40320) (f := 16) (ga := 11) (ua := 5) (gd := 16) (ud := 0)
    size75 size76 (by decide +kernel)

theorem join76 : Between b75 b76 11980800 :=
  edge75_76.meeting (by decide)

theorem edge76_77 : Edge b76 b77 29319840 :=
  edge_of_check (n := 40320) (f := 16) (ga := 16) (ua := 0) (gd := 2) (ud := 14)
    size76 size77 (by decide +kernel)

theorem join77 : Between b76 b77 29343600 :=
  edge76_77.meeting (by decide)

theorem edge77_00 : Edge b77 emptyRow 2419200 :=
  edge_of_check (n := 4) (f := 2) (ga := 2) (ua := 0) (gd := 0) (ud := 2)
    size77 size00 (by decide +kernel)

theorem join78 : Between b77 emptyRow 2419200 :=
  edge77_00.exit

end Greedy.Bands.Data
