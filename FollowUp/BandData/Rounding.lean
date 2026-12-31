module

public import FollowUp.BandData.Edges01
public import FollowUp.BandData.Edges26
public import FollowUp.BandData.Edges41
public import FollowUp.BandData.Edges49
public import FollowUp.BandData.Edges58
public import FollowUp.BandData.Edges66
public import FollowUp.BandData.Edges72

/-!
# Density and total rounding loss

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

theorem weight :
    totalMass table = 26101289438280 := by decide +kernel

theorem chain : Chain emptyRow table 6152610765 :=
    chain_step (u := 20361600) (v := 6132249165) (d := b01) join01 (by decide) <|
    chain_step (u := 34268640) (v := 6097980525) (d := b02) join02 (by decide) <|
    chain_step (u := 24882480) (v := 6073098045) (d := b03) join03 (by decide) <|
    chain_step (u := 54024600) (v := 6019073445) (d := b04) join04 (by decide) <|
    chain_step (u := 37104480) (v := 5981968965) (d := b05) join05 (by decide) <|
    chain_step (u := 55480320) (v := 5926488645) (d := b06) join06 (by decide) <|
    chain_step (u := 14028000) (v := 5912460645) (d := b07) join07 (by decide) <|
    chain_step (u := 9542400) (v := 5902918245) (d := b08) join08 (by decide) <|
    chain_step (u := 58905000) (v := 5844013245) (d := b09) join09 (by decide) <|
    chain_step (u := 104025600) (v := 5739987645) (d := b10) join10 (by decide) <|
    chain_step (u := 31651200) (v := 5708336445) (d := b11) join11 (by decide) <|
    chain_step (u := 161884800) (v := 5546451645) (d := b12) join12 (by decide) <|
    chain_step (u := 53524800) (v := 5492926845) (d := b13) join13 (by decide) <|
    chain_step (u := 33642000) (v := 5459284845) (d := b14) join14 (by decide) <|
    chain_step (u := 30088800) (v := 5429196045) (d := b15) join15 (by decide) <|
    chain_step (u := 0) (v := 5429196045) (d := b16) join16 (by decide) <|
    chain_step (u := 10886400) (v := 5418309645) (d := b17) join17 (by decide) <|
    chain_step (u := 108259200) (v := 5310050445) (d := b18) join18 (by decide) <|
    chain_step (u := 109166400) (v := 5200884045) (d := b19) join19 (by decide) <|
    chain_step (u := 34095600) (v := 5166788445) (d := b20) join20 (by decide) <|
    chain_step (u := 251533800) (v := 4915254645) (d := b21) join21 (by decide) <|
    chain_step (u := 124992000) (v := 4790262645) (d := b22) join22 (by decide) <|
    chain_step (u := 170402400) (v := 4619860245) (d := b23) join23 (by decide) <|
    chain_step (u := 295031520) (v := 4324828725) (d := b24) join24 (by decide) <|
    chain_step (u := 373005780) (v := 3951822945) (d := b25) join25 (by decide) <|
    chain_step (u := 13407030) (v := 3938415915) (d := b26) join26 (by decide) <|
    chain_step (u := 84369600) (v := 3854046315) (d := b27) join27 (by decide) <|
    chain_step (u := 57374730) (v := 3796671585) (d := b28) join28 (by decide) <|
    chain_step (u := 34020000) (v := 3762651585) (d := b29) join29 (by decide) <|
    chain_step (u := 7257600) (v := 3755393985) (d := b30) join30 (by decide) <|
    chain_step (u := 30675400) (v := 3724718585) (d := b31) join31 (by decide) <|
    chain_step (u := 49109200) (v := 3675609385) (d := b32) join32 (by decide) <|
    chain_step (u := 19353600) (v := 3656255785) (d := b33) join33 (by decide) <|
    chain_step (u := 73704960) (v := 3582550825) (d := b34) join34 (by decide) <|
    chain_step (u := 76994400) (v := 3505556425) (d := b35) join35 (by decide) <|
    chain_step (u := 31977960) (v := 3473578465) (d := b36) join36 (by decide) <|
    chain_step (u := 22822800) (v := 3450755665) (d := b37) join37 (by decide) <|
    chain_step (u := 130562220) (v := 3320193445) (d := b38) join38 (by decide) <|
    chain_step (u := 68845440) (v := 3251348005) (d := b39) join39 (by decide) <|
    chain_step (u := 256898250) (v := 2994449755) (d := b40) join40 (by decide) <|
    chain_step (u := 41418720) (v := 2953031035) (d := b41) join41 (by decide) <|
    chain_step (u := 162091860) (v := 2790939175) (d := b42) join42 (by decide) <|
    chain_step (u := 85222200) (v := 2705716975) (d := b43) join43 (by decide) <|
    chain_step (u := 132914880) (v := 2572802095) (d := b44) join44 (by decide) <|
    chain_step (u := 82320840) (v := 2490481255) (d := b45) join45 (by decide) <|
    chain_step (u := 277133955) (v := 2213347300) (d := b46) join46 (by decide) <|
    chain_step (u := 292126800) (v := 1921220500) (d := b47) join47 (by decide) <|
    chain_step (u := 49918680) (v := 1871301820) (d := b48) join48 (by decide) <|
    chain_step (u := 45394650) (v := 1825907170) (d := b49) join49 (by decide) <|
    chain_step (u := 205906050) (v := 1620001120) (d := b50) join50 (by decide) <|
    chain_step (u := 26535600) (v := 1593465520) (d := b51) join51 (by decide) <|
    chain_step (u := 403200) (v := 1593062320) (d := b52) join52 (by decide) <|
    chain_step (u := 39866400) (v := 1553195920) (d := b53) join53 (by decide) <|
    chain_step (u := 23301936) (v := 1529893984) (d := b54) join54 (by decide) <|
    chain_step (u := 25704000) (v := 1504189984) (d := b55) join55 (by decide) <|
    chain_step (u := 6541920) (v := 1497648064) (d := b56) join56 (by decide) <|
    chain_step (u := 46169760) (v := 1451478304) (d := b57) join57 (by decide) <|
    chain_step (u := 16407552) (v := 1435070752) (d := b58) join58 (by decide) <|
    chain_step (u := 4495680) (v := 1430575072) (d := b59) join59 (by decide) <|
    chain_step (u := 12311040) (v := 1418264032) (d := b60) join60 (by decide) <|
    chain_step (u := 85878576) (v := 1332385456) (d := b61) join61 (by decide) <|
    chain_step (u := 42993216) (v := 1289392240) (d := b62) join62 (by decide) <|
    chain_step (u := 83500200) (v := 1205892040) (d := b63) join63 (by decide) <|
    chain_step (u := 19789560) (v := 1186102480) (d := b64) join64 (by decide) <|
    chain_step (u := 58067520) (v := 1128034960) (d := b65) join65 (by decide) <|
    chain_step (u := 70015400) (v := 1058019560) (d := b66) join66 (by decide) <|
    chain_step (u := 66769920) (v := 991249640) (d := b67) join67 (by decide) <|
    chain_step (u := 26741120) (v := 964508520) (d := b68) join68 (by decide) <|
    chain_step (u := 279512800) (v := 684995720) (d := b69) join69 (by decide) <|
    chain_step (u := 197286950) (v := 487708770) (d := b70) join70 (by decide) <|
    chain_step (u := 41159580) (v := 446549190) (d := b71) join71 (by decide) <|
    chain_step (u := 53155440) (v := 393393750) (d := b72) join72 (by decide) <|
    chain_step (u := 206930430) (v := 186463320) (d := b73) join73 (by decide) <|
    chain_step (u := 102807720) (v := 83655600) (d := b74) join74 (by decide) <|
    chain_step (u := 39912000) (v := 43743600) (d := b75) join75 (by decide) <|
    chain_step (u := 11980800) (v := 31762800) (d := b76) join76 (by decide) <|
    chain_step (u := 29343600) (v := 2419200) (d := b77) join77 (by decide) <|
    chain_end join78

theorem lower (N : ℕ) :
    26101289438280 * N ≤ scale * (6152610765 + denom*totalCount N table) := by
  rw [← weight]
  exact chain.lower N

end Greedy.Bands.Data
