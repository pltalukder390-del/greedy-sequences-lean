module

public import FollowUp.MirrorProfile

/-!
# The seven symmetric cases, checked in the kernel
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

def word6 := coded 107 13
    0x2f637a0b81dcc07f03f81fc0fe
    0xdec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checked6 : verify 6 8 107 13 word6 = true := by
  decide +kernel

theorem profile6 : Profile 6 8 107 13 (tri 3 2) := by
  apply profile_tri (q := 3) (l := 2) (u := 46) (by decide) (by decide) checked6
  · decide +kernel
  · unfold mismatch; decide +kernel
  · decide +kernel

def word8 := coded 174 17
    0x5fb06fd017ec01e718f3803fe01ff00ff807fc03fe
    0x6fd8

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checked8 : verify 8 10 174 17 word8 = true := by
  decide +kernel

theorem profile8 : Profile 8 10 174 17 (tri 4 3) := by
  apply profile_tri (q := 4) (l := 3) (u := 77) (by decide) (by decide) checked8
  · decide +kernel
  · unfold mismatch; decide +kernel
  · decide +kernel

def word10 := coded 257 21
    0xbfd80dfec06ff6003fb001f9c1c7cf001ffc00ffe007ff003ff801ffc00ffe
    0x37fb0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checked10 : verify 10 12 257 21 word10 = true := by
  decide +kernel

theorem profile10 : Profile 10 12 257 21 (tri 5 4) := by
  apply profile_tri (q := 5) (l := 4) (u := 116) (by decide) (by decide) checked10
  · decide +kernel
  · unfold mismatch; decide +kernel
  · decide +kernel

def word12 := coded 356 25
    0x17fec01bff6008ffb0047fdc011fef0007e7c183f3e000fff8007ffc003ffe001fff000fff8007ffc003ffe
    0x1bff60

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checked12 : verify 12 14 356 25 word12 = true := by
  decide +kernel

theorem profile12 : Profile 12 14 356 25 (tri 6 5) := by
  apply profile_tri (q := 6) (l := 5) (u := 163) (by decide) (by decide) checked12
  · decide +kernel
  · unfold mismatch; decide +kernel
  · decide +kernel

def word14 := coded 516 29
    0x1ffd8008ffee0023ff78031ffbc018ffde00c7fef0063ff70011ffbc0007f9f01c1fcfc0007fff0003fff8001fffc000fffe0007fff0003fff8001fffc000fffe
    0xdffec0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checked14 : verify 14 16 516 29 word14 = true := by
  decide +kernel

theorem profile14 : Profile 14 16 516 29 (tri 7 6) := by
  apply profile_tri (q := 7) (l := 6) (u := 218) (by decide) (by decide) checked14
  · decide +kernel
  · unfold mismatch; decide +kernel
  · decide +kernel

def word16 := coded 653 33
    0x3ffec0011fff700047ffbc0063ffde0031ffef0018fff7800c7ffbc0041ffdf00107fefc0001fe7f0180ff3f80003fffe0001ffff0000ffff80007fffc0003fffe0001ffff0000ffff80007fffc0003fffe
    0x6fffd80

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checked16 : verify 16 18 653 33 word16 = true := by
  decide +kernel

theorem profile16 : Profile 16 18 653 33 (tri 8 7) := by
  apply profile_tri (q := 8) (l := 7) (u := 281) (by decide) (by decide) checked16
  · decide +kernel
  · unfold mismatch; decide +kernel
  · decide +kernel

def word18 := coded 806 37
    0x7fff600023fffb80008fffde000c7ffef00063fff780031fffbc0018fffde00083ffef00041fff7c00107ffbf00001ff9fc01c07fcff00001ffffc0000ffffe00007ffff00003ffff80001ffffc0000ffffe00007ffff00003ffff80001ffffc0000ffffe
    0x37fffb00

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checked18 : verify 18 20 806 37 word18 = true := by
  decide +kernel

theorem profile18 : Profile 18 20 806 37 (tri 9 8) := by
  apply profile_tri (q := 9) (l := 8) (u := 352) (by decide) (by decide) checked18
  · decide +kernel
  · unfold mismatch; decide +kernel
  · decide +kernel

end Greedy.Mirror
