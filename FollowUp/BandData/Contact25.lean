module

public import FollowUp.BandData.Table

/-!
# Contacts for source rows 25 through 31

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

def gaps25_2 : List (List ℕ) := [[1], [2], [3], [4], [5], [6], [7], [8]]

theorem cover25_2 :
    Covers 2 b25.p b25.w (windows 2 14 b25.p b25.w gaps25_2).2 :=
  windows_cover (P := gaps25_2) (f := 14) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok25_2_47 : Cleared b25 (2,b47) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 30719)
    cover25_2 fit47 (by decide +kernel)

def gaps25_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 6], [1, 8], [2, 1], [2, 2], [2, 3], [2, 4], [2, 7], [3, 1], [3, 2], [3, 3], [3, 6], [3, 7], [4, 1], [4, 2], [4, 3], [4, 5], [5, 2], [6, 1], [6, 3], [7, 1], [7, 2], [8, 1]]

theorem cover25_3 :
    Covers 3 b25.p b25.w (windows 3 14 b25.p b25.w gaps25_3).2 :=
  windows_cover (P := gaps25_3) (f := 14) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok25_3_70 : Cleared b25 (3,b70) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 46083)
    cover25_3 fit70 (by decide +kernel)

theorem clean25 : Clean table b25 :=
  of_contacts (R := [(2,b47), (3,b70)]) (by decide +kernel) <|
    all_cons (ok25_2_47) <|
    all_cons (ok25_3_70) <|
    all_nil

def gaps26_2 : List (List ℕ) := [[1], [2], [3], [4], [5], [6], [7], [8]]

theorem cover26_2 :
    Covers 2 b26.p b26.w (windows 2 14 b26.p b26.w gaps26_2).2 :=
  windows_cover (P := gaps26_2) (f := 14) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok26_2_48 : Cleared b26 (2,b48) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 30719)
    cover26_2 fit48 (by decide +kernel)

def gaps26_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 6], [1, 8], [2, 1], [2, 2], [2, 3], [2, 4], [2, 7], [3, 1], [3, 2], [3, 3], [3, 6], [4, 1], [4, 2], [4, 3], [4, 5], [5, 2], [6, 1], [6, 3], [7, 2], [8, 1]]

theorem cover26_3 :
    Covers 3 b26.p b26.w (windows 3 14 b26.p b26.w gaps26_3).2 :=
  windows_cover (P := gaps26_3) (f := 14) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok26_3_71 : Cleared b26 (3,b71) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 46083)
    cover26_3 fit71 (by decide +kernel)

theorem clean26 : Clean table b26 :=
  of_contacts (R := [(2,b48), (3,b71)]) (by decide +kernel) <|
    all_cons (ok26_2_48) <|
    all_cons (ok26_3_71) <|
    all_nil

def gaps27_2 : List (List ℕ) := [[1], [2], [3], [4], [5], [6], [7], [8]]

theorem cover27_2 :
    Covers 2 b27.p b27.w (windows 2 14 b27.p b27.w gaps27_2).2 :=
  windows_cover (P := gaps27_2) (f := 14) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok27_2_49 : Cleared b27 (2,b49) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 30719)
    cover27_2 fit49 (by decide +kernel)

def gaps27_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 8], [2, 1], [2, 2], [2, 3], [2, 4], [2, 7], [3, 1], [3, 2], [3, 3], [3, 6], [4, 1], [4, 2], [4, 3], [4, 5], [5, 2], [5, 4], [6, 1], [6, 3], [7, 1], [7, 2], [8, 1]]

theorem cover27_3 :
    Covers 3 b27.p b27.w (windows 3 14 b27.p b27.w gaps27_3).2 :=
  windows_cover (P := gaps27_3) (f := 14) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok27_3_72 : Cleared b27 (3,b72) :=
  covers_avoids (l := 7) (u := 3) (v := 1) (h := 46083)
    cover27_3 fit72 (by decide +kernel)

theorem clean27 : Clean table b27 :=
  of_contacts (R := [(2,b49), (3,b72)]) (by decide +kernel) <|
    all_cons (ok27_2_49) <|
    all_cons (ok27_3_72) <|
    all_nil

def gaps28_2 : List (List ℕ) := [[1], [2], [3], [4], [6], [8]]

theorem cover28_2 :
    Covers 2 b28.p b28.w (windows 2 8 b28.p b28.w gaps28_2).2 :=
  windows_cover (P := gaps28_2) (f := 8) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok28_2_50 : Cleared b28 (2,b50) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 383)
    cover28_2 fit50 (by decide +kernel)

def gaps28_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 6], [1, 8], [2, 1], [2, 2], [2, 3], [2, 4], [2, 6], [3, 1], [3, 2], [3, 3], [3, 6], [4, 1], [4, 2], [4, 3], [6, 1], [6, 3], [8, 1]]

theorem cover28_3 :
    Covers 3 b28.p b28.w (windows 3 8 b28.p b28.w gaps28_3).2 :=
  windows_cover (P := gaps28_3) (f := 8) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok28_3_73 : Cleared b28 (3,b73) :=
  covers_avoids (l := 140) (u := 8) (v := 1) (h := 579)
    cover28_3 fit73 (by decide +kernel)

theorem clean28 : Clean table b28 :=
  of_contacts (R := [(2,b50), (3,b73)]) (by decide +kernel) <|
    all_cons (ok28_2_50) <|
    all_cons (ok28_3_73) <|
    all_nil

def gaps29_2 : List (List ℕ) := [[1], [2]]

theorem cover29_2 :
    Covers 2 b29.p b29.w (windows 2 2 b29.p b29.w gaps29_2).2 :=
  windows_cover (P := gaps29_2) (f := 2) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok29_2_51 : Cleared b29 (2,b51) :=
  covers_avoids (l := 3) (u := 2) (v := 1) (h := 9)
    cover29_2 fit51 (by decide +kernel)

theorem ok29_2_52 : Cleared b29 (2,b52) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 9)
    cover29_2 fit52 (by decide +kernel)

theorem ok29_2_53 : Cleared b29 (2,b53) :=
  covers_avoids (l := 1440) (u := 11) (v := 1) (h := 9)
    cover29_2 fit53 (by decide +kernel)

theorem ok29_2_54 : Cleared b29 (2,b54) :=
  covers_avoids (l := 7200) (u := 13) (v := 1) (h := 9)
    cover29_2 fit54 (by decide +kernel)

theorem ok29_2_55 : Cleared b29 (2,b55) :=
  covers_avoids (l := 1440) (u := 11) (v := 1) (h := 9)
    cover29_2 fit55 (by decide +kernel)

theorem ok29_2_56 : Cleared b29 (2,b56) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 9)
    cover29_2 fit56 (by decide +kernel)

def gaps29_3 : List (List ℕ) := [[1, 1], [1, 2], [2, 1]]

theorem cover29_3 :
    Covers 3 b29.p b29.w (windows 3 2 b29.p b29.w gaps29_3).2 :=
  windows_cover (P := gaps29_3) (f := 2) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok29_3_74 : Cleared b29 (3,b74) :=
  covers_avoids (l := 6720) (u := 13) (v := 1) (h := 15)
    cover29_3 fit74 (by decide +kernel)

theorem ok29_3_75 : Cleared b29 (3,b75) :=
  covers_avoids (l := 160) (u := 8) (v := 1) (h := 15)
    cover29_3 fit75 (by decide +kernel)

theorem ok29_3_76 : Cleared b29 (3,b76) :=
  covers_avoids (l := 3360) (u := 12) (v := 1) (h := 15)
    cover29_3 fit76 (by decide +kernel)

theorem ok29_3_77 : Cleared b29 (3,b77) :=
  covers_avoids (l := 1) (u := 0) (v := 3) (h := 15)
    cover29_3 fit77 (by decide +kernel)

theorem clean29 : Clean table b29 :=
  of_contacts (R := [(2,b51), (2,b52), (2,b53), (2,b54), (2,b55), (2,b56), (3,b74), (3,b75), (3,b76), (3,b77)]) (by decide +kernel) <|
    all_cons (ok29_2_51) <|
    all_cons (ok29_2_52) <|
    all_cons (ok29_2_53) <|
    all_cons (ok29_2_54) <|
    all_cons (ok29_2_55) <|
    all_cons (ok29_2_56) <|
    all_cons (ok29_3_74) <|
    all_cons (ok29_3_75) <|
    all_cons (ok29_3_76) <|
    all_cons (ok29_3_77) <|
    all_nil

def gaps30_2 : List (List ℕ) := [[1], [2]]

theorem cover30_2 :
    Covers 2 b30.p b30.w (windows 2 2 b30.p b30.w gaps30_2).2 :=
  windows_cover (P := gaps30_2) (f := 2) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok30_2_57 : Cleared b30 (2,b57) :=
  covers_avoids (l := 4800) (u := 13) (v := 1) (h := 7)
    cover30_2 fit57 (by decide +kernel)

theorem ok30_2_58 : Cleared b30 (2,b58) :=
  covers_avoids (l := 480) (u := 9) (v := 1) (h := 7)
    cover30_2 fit58 (by decide +kernel)

theorem ok30_2_59 : Cleared b30 (2,b59) :=
  covers_avoids (l := 240) (u := 8) (v := 1) (h := 7)
    cover30_2 fit59 (by decide +kernel)

theorem ok30_2_60 : Cleared b30 (2,b60) :=
  covers_avoids (l := 160) (u := 8) (v := 1) (h := 7)
    cover30_2 fit60 (by decide +kernel)

theorem ok30_2_61 : Cleared b30 (2,b61) :=
  covers_avoids (l := 6400) (u := 13) (v := 1) (h := 7)
    cover30_2 fit61 (by decide +kernel)

theorem ok30_2_62 : Cleared b30 (2,b62) :=
  covers_avoids (l := 1) (u := 0) (v := 3) (h := 7)
    cover30_2 fit62 (by decide +kernel)

theorem clean30 : Clean table b30 :=
  of_contacts (R := [(2,b57), (2,b58), (2,b59), (2,b60), (2,b61), (2,b62)]) (by decide +kernel) <|
    all_cons (ok30_2_57) <|
    all_cons (ok30_2_58) <|
    all_cons (ok30_2_59) <|
    all_cons (ok30_2_60) <|
    all_cons (ok30_2_61) <|
    all_cons (ok30_2_62) <|
    all_nil

def gaps31_2 : List (List ℕ) := [[1], [2], [3]]

theorem cover31_2 :
    Covers 2 b31.p b31.w (windows 2 13 b31.p b31.w gaps31_2).2 :=
  windows_cover (P := gaps31_2) (f := 13) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok31_2_63 : Cleared b31 (2,b63) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 13824)
    cover31_2 fit63 (by decide +kernel)

theorem ok31_2_64 : Cleared b31 (2,b64) :=
  covers_avoids (l := 5) (u := 3) (v := 1) (h := 13824)
    cover31_2 fit64 (by decide +kernel)

theorem ok31_2_65 : Cleared b31 (2,b65) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 13824)
    cover31_2 fit65 (by decide +kernel)

theorem clean31 : Clean table b31 :=
  of_contacts (R := [(2,b63), (2,b64), (2,b65)]) (by decide +kernel) <|
    all_cons (ok31_2_63) <|
    all_cons (ok31_2_64) <|
    all_cons (ok31_2_65) <|
    all_nil

end Greedy.Bands.Data
