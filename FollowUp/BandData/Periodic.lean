module

public import FollowUp.BandData.Contact01
public import FollowUp.BandData.Contact06
public import FollowUp.BandData.Contact11
public import FollowUp.BandData.Contact18
public import FollowUp.BandData.Contact25
public import FollowUp.BandData.Contact32

/-!
# Every contact is excluded

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

theorem clean : ∀ s ∈ table, Clean table s :=
    all_cons (clean01) <|
    all_cons (clean02) <|
    all_cons (clean03) <|
    all_cons (clean04) <|
    all_cons (clean05) <|
    all_cons (clean06) <|
    all_cons (clean07) <|
    all_cons (clean08) <|
    all_cons (clean09) <|
    all_cons (clean10) <|
    all_cons (clean11) <|
    all_cons (clean12) <|
    all_cons (clean13) <|
    all_cons (clean14) <|
    all_cons (clean15) <|
    all_cons (clean16) <|
    all_cons (clean17) <|
    all_cons (clean18) <|
    all_cons (clean19) <|
    all_cons (clean20) <|
    all_cons (clean21) <|
    all_cons (clean22) <|
    all_cons (clean23) <|
    all_cons (clean24) <|
    all_cons (clean25) <|
    all_cons (clean26) <|
    all_cons (clean27) <|
    all_cons (clean28) <|
    all_cons (clean29) <|
    all_cons (clean30) <|
    all_cons (clean31) <|
    all_cons (clean32) <|
    all_cons (clean33) <|
    all_cons (clean34) <|
    all_cons (clean35) <|
    all_cons (clean36) <|
    all_cons (clean37) <|
    all_cons (clean38) <|
    all_cons (clean39) <|
    all_cons (vacuous (s := b40) (by decide) table_upper) <|
    all_cons (vacuous (s := b41) (by decide) table_upper) <|
    all_cons (vacuous (s := b42) (by decide) table_upper) <|
    all_cons (vacuous (s := b43) (by decide) table_upper) <|
    all_cons (vacuous (s := b44) (by decide) table_upper) <|
    all_cons (vacuous (s := b45) (by decide) table_upper) <|
    all_cons (vacuous (s := b46) (by decide) table_upper) <|
    all_cons (vacuous (s := b47) (by decide) table_upper) <|
    all_cons (vacuous (s := b48) (by decide) table_upper) <|
    all_cons (vacuous (s := b49) (by decide) table_upper) <|
    all_cons (vacuous (s := b50) (by decide) table_upper) <|
    all_cons (vacuous (s := b51) (by decide) table_upper) <|
    all_cons (vacuous (s := b52) (by decide) table_upper) <|
    all_cons (vacuous (s := b53) (by decide) table_upper) <|
    all_cons (vacuous (s := b54) (by decide) table_upper) <|
    all_cons (vacuous (s := b55) (by decide) table_upper) <|
    all_cons (vacuous (s := b56) (by decide) table_upper) <|
    all_cons (vacuous (s := b57) (by decide) table_upper) <|
    all_cons (vacuous (s := b58) (by decide) table_upper) <|
    all_cons (vacuous (s := b59) (by decide) table_upper) <|
    all_cons (vacuous (s := b60) (by decide) table_upper) <|
    all_cons (vacuous (s := b61) (by decide) table_upper) <|
    all_cons (vacuous (s := b62) (by decide) table_upper) <|
    all_cons (vacuous (s := b63) (by decide) table_upper) <|
    all_cons (vacuous (s := b64) (by decide) table_upper) <|
    all_cons (vacuous (s := b65) (by decide) table_upper) <|
    all_cons (vacuous (s := b66) (by decide) table_upper) <|
    all_cons (vacuous (s := b67) (by decide) table_upper) <|
    all_cons (vacuous (s := b68) (by decide) table_upper) <|
    all_cons (vacuous (s := b69) (by decide) table_upper) <|
    all_cons (vacuous (s := b70) (by decide) table_upper) <|
    all_cons (vacuous (s := b71) (by decide) table_upper) <|
    all_cons (vacuous (s := b72) (by decide) table_upper) <|
    all_cons (vacuous (s := b73) (by decide) table_upper) <|
    all_cons (vacuous (s := b74) (by decide) table_upper) <|
    all_cons (vacuous (s := b75) (by decide) table_upper) <|
    all_cons (vacuous (s := b76) (by decide) table_upper) <|
    all_cons (vacuous (s := b77) (by decide) table_upper) <|
    all_nil

end Greedy.Bands.Data
