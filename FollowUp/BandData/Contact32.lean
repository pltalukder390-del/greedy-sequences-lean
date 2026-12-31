module

public import FollowUp.BandData.Table

/-!
# Contacts for source rows 32 through 39

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

def gaps32_2 : List (List ℕ) := [[1], [2], [3], [4]]

theorem cover32_2 :
    Covers 2 b32.p b32.w (windows 2 4 b32.p b32.w gaps32_2).2 :=
  windows_cover (P := gaps32_2) (f := 4) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok32_2_66 : Cleared b32 (2,b66) :=
  covers_avoids (l := 27) (u := 5) (v := 1) (h := 34)
    cover32_2 fit66 (by decide +kernel)

theorem clean32 : Clean table b32 :=
  of_contacts (R := [(2,b66)]) (by decide +kernel) <|
    all_cons (ok32_2_66) <|
    all_nil

def gaps33_2 : List (List ℕ) := [[1], [2], [3], [4]]

theorem cover33_2 :
    Covers 2 b33.p b33.w (windows 2 5 b33.p b33.w gaps33_2).2 :=
  windows_cover (P := gaps33_2) (f := 5) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok33_2_67 : Cleared b33 (2,b67) :=
  covers_avoids (l := 540) (u := 10) (v := 1) (h := 63)
    cover33_2 fit67 (by decide +kernel)

theorem ok33_2_68 : Cleared b33 (2,b68) :=
  covers_avoids (l := 54) (u := 6) (v := 1) (h := 63)
    cover33_2 fit68 (by decide +kernel)

theorem clean33 : Clean table b33 :=
  of_contacts (R := [(2,b67), (2,b68)]) (by decide +kernel) <|
    all_cons (ok33_2_67) <|
    all_cons (ok33_2_68) <|
    all_nil

def gaps34_2 : List (List ℕ) := [[1], [2], [3], [4]]

theorem cover34_2 :
    Covers 2 b34.p b34.w (windows 2 15 b34.p b34.w gaps34_2).2 :=
  windows_cover (P := gaps34_2) (f := 15) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok34_2_69 : Cleared b34 (2,b69) :=
  covers_avoids (l := 3) (u := 2) (v := 1) (h := 46079)
    cover34_2 fit69 (by decide +kernel)

theorem clean34 : Clean table b34 :=
  of_contacts (R := [(2,b69)]) (by decide +kernel) <|
    all_cons (ok34_2_69) <|
    all_nil

def gaps35_2 : List (List ℕ) := [[1], [2], [3], [4]]

theorem cover35_2 :
    Covers 2 b35.p b35.w (windows 2 15 b35.p b35.w gaps35_2).2 :=
  windows_cover (P := gaps35_2) (f := 15) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok35_2_70 : Cleared b35 (2,b70) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 46079)
    cover35_2 fit70 (by decide +kernel)

theorem clean35 : Clean table b35 :=
  of_contacts (R := [(2,b70)]) (by decide +kernel) <|
    all_cons (ok35_2_70) <|
    all_nil

def gaps36_2 : List (List ℕ) := [[1], [2], [3], [4]]

theorem cover36_2 :
    Covers 2 b36.p b36.w (windows 2 15 b36.p b36.w gaps36_2).2 :=
  windows_cover (P := gaps36_2) (f := 15) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok36_2_71 : Cleared b36 (2,b71) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 46079)
    cover36_2 fit71 (by decide +kernel)

theorem clean36 : Clean table b36 :=
  of_contacts (R := [(2,b71)]) (by decide +kernel) <|
    all_cons (ok36_2_71) <|
    all_nil

def gaps37_2 : List (List ℕ) := [[1], [2], [3], [4]]

theorem cover37_2 :
    Covers 2 b37.p b37.w (windows 2 15 b37.p b37.w gaps37_2).2 :=
  windows_cover (P := gaps37_2) (f := 15) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok37_2_72 : Cleared b37 (2,b72) :=
  covers_avoids (l := 7) (u := 3) (v := 1) (h := 46079)
    cover37_2 fit72 (by decide +kernel)

theorem clean37 : Clean table b37 :=
  of_contacts (R := [(2,b72)]) (by decide +kernel) <|
    all_cons (ok37_2_72) <|
    all_nil

def gaps38_2 : List (List ℕ) := [[1], [2], [3], [4]]

theorem cover38_2 :
    Covers 2 b38.p b38.w (windows 2 16 b38.p b38.w gaps38_2).2 :=
  windows_cover (P := gaps38_2) (f := 16) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok38_2_73 : Cleared b38 (2,b73) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 80639)
    cover38_2 fit73 (by decide +kernel)

theorem clean38 : Clean table b38 :=
  of_contacts (R := [(2,b73)]) (by decide +kernel) <|
    all_cons (ok38_2_73) <|
    all_nil

def gaps39_2 : List (List ℕ) := [[2]]

theorem cover39_2 :
    Covers 2 b39.p b39.w (windows 2 1 b39.p b39.w gaps39_2).2 :=
  windows_cover (P := gaps39_2) (f := 1) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok39_2_74 : Cleared b39 (2,b74) :=
  covers_avoids (l := 20160) (u := 15) (v := 1) (h := 3)
    cover39_2 fit74 (by decide +kernel)

theorem ok39_2_75 : Cleared b39 (2,b75) :=
  covers_avoids (l := 480) (u := 9) (v := 1) (h := 3)
    cover39_2 fit75 (by decide +kernel)

theorem ok39_2_76 : Cleared b39 (2,b76) :=
  covers_avoids (l := 10080) (u := 14) (v := 1) (h := 3)
    cover39_2 fit76 (by decide +kernel)

theorem ok39_2_77 : Cleared b39 (2,b77) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 3)
    cover39_2 fit77 (by decide +kernel)

theorem clean39 : Clean table b39 :=
  of_contacts (R := [(2,b74), (2,b75), (2,b76), (2,b77)]) (by decide +kernel) <|
    all_cons (ok39_2_74) <|
    all_cons (ok39_2_75) <|
    all_cons (ok39_2_76) <|
    all_cons (ok39_2_77) <|
    all_nil

end Greedy.Bands.Data
