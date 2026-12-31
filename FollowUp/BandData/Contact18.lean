module

public import FollowUp.BandData.Table

/-!
# Contacts for source rows 18 through 24

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

def gaps18_2 : List (List ℕ) := [[1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11], [12]]

theorem cover18_2 :
    Covers 2 b18.p b18.w (windows 2 13 b18.p b18.w gaps18_2).2 :=
  windows_cover (P := gaps18_2) (f := 13) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok18_2_40 : Cleared b18 (2,b40) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 9215)
    cover18_2 fit40 (by decide +kernel)

def gaps18_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [1, 10], [2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [2, 9], [2, 10], [2, 12], [3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9], [3, 10], [3, 11], [4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [4, 6], [4, 7], [4, 8], [4, 12], [5, 1], [5, 2], [5, 3], [5, 4], [5, 5], [5, 6], [5, 8], [5, 9], [6, 1], [6, 2], [6, 3], [6, 4], [6, 5], [6, 7], [7, 1], [7, 2], [7, 3], [7, 4], [7, 7], [7, 9], [8, 1], [8, 2], [8, 3], [8, 4], [8, 5], [8, 7], [9, 1], [9, 2], [9, 3], [9, 4], [9, 5], [10, 1], [10, 2], [10, 3], [10, 7], [10, 10], [11, 2], [11, 3], [12, 1], [12, 2]]

theorem cover18_3 :
    Covers 3 b18.p b18.w (windows 3 13 b18.p b18.w gaps18_3).2 :=
  windows_cover (P := gaps18_3) (f := 13) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok18_3_63 : Cleared b18 (3,b63) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 13824)
    cover18_3 fit63 (by decide +kernel)

theorem clean18 : Clean table b18 :=
  of_contacts (R := [(2,b40), (3,b63)]) (by decide +kernel) <|
    all_cons (ok18_2_40) <|
    all_cons (ok18_3_63) <|
    all_nil

def gaps19_2 : List (List ℕ) := [[1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11], [12]]

theorem cover19_2 :
    Covers 2 b19.p b19.w (windows 2 13 b19.p b19.w gaps19_2).2 :=
  windows_cover (P := gaps19_2) (f := 13) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok19_2_41 : Cleared b19 (2,b41) :=
  covers_avoids (l := 5) (u := 3) (v := 1) (h := 9215)
    cover19_2 fit41 (by decide +kernel)

def gaps19_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [1, 10], [2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [2, 9], [2, 10], [2, 12], [3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9], [3, 10], [3, 11], [4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [4, 6], [4, 7], [4, 8], [4, 12], [5, 1], [5, 2], [5, 3], [5, 4], [5, 5], [5, 6], [5, 8], [5, 9], [6, 1], [6, 2], [6, 3], [6, 4], [6, 5], [6, 7], [7, 1], [7, 2], [7, 3], [7, 4], [7, 7], [7, 9], [8, 1], [8, 2], [8, 3], [8, 4], [8, 5], [8, 7], [9, 1], [9, 2], [9, 3], [9, 4], [9, 5], [10, 1], [10, 2], [10, 3], [10, 4], [10, 7], [10, 10], [11, 2], [11, 3], [12, 1], [12, 2], [12, 3]]

theorem cover19_3 :
    Covers 3 b19.p b19.w (windows 3 13 b19.p b19.w gaps19_3).2 :=
  windows_cover (P := gaps19_3) (f := 13) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok19_3_64 : Cleared b19 (3,b64) :=
  covers_avoids (l := 5) (u := 3) (v := 1) (h := 13824)
    cover19_3 fit64 (by decide +kernel)

theorem clean19 : Clean table b19 :=
  of_contacts (R := [(2,b41), (3,b64)]) (by decide +kernel) <|
    all_cons (ok19_2_41) <|
    all_cons (ok19_3_64) <|
    all_nil

def gaps20_2 : List (List ℕ) := [[1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11], [12]]

theorem cover20_2 :
    Covers 2 b20.p b20.w (windows 2 13 b20.p b20.w gaps20_2).2 :=
  windows_cover (P := gaps20_2) (f := 13) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok20_2_42 : Cleared b20 (2,b42) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 9215)
    cover20_2 fit42 (by decide +kernel)

def gaps20_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [1, 10], [1, 11], [2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [2, 9], [2, 10], [2, 12], [3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9], [3, 10], [3, 11], [4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [4, 6], [4, 7], [4, 8], [4, 12], [5, 1], [5, 2], [5, 3], [5, 4], [5, 5], [5, 6], [5, 8], [5, 9], [6, 1], [6, 2], [6, 3], [6, 4], [6, 5], [6, 7], [6, 10], [7, 1], [7, 2], [7, 3], [7, 4], [7, 7], [7, 9], [8, 1], [8, 2], [8, 3], [8, 4], [8, 5], [8, 7], [9, 1], [9, 2], [9, 3], [9, 4], [9, 5], [10, 1], [10, 2], [10, 3], [10, 4], [10, 7], [10, 10], [11, 1], [11, 2], [11, 3], [12, 1], [12, 2]]

theorem cover20_3 :
    Covers 3 b20.p b20.w (windows 3 13 b20.p b20.w gaps20_3).2 :=
  windows_cover (P := gaps20_3) (f := 13) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok20_3_65 : Cleared b20 (3,b65) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 13824)
    cover20_3 fit65 (by decide +kernel)

theorem clean20 : Clean table b20 :=
  of_contacts (R := [(2,b42), (3,b65)]) (by decide +kernel) <|
    all_cons (ok20_2_42) <|
    all_cons (ok20_3_65) <|
    all_nil

def gaps21_2 : List (List ℕ) := [[1], [2], [3], [4], [5], [6], [7], [8], [9], [10]]

theorem cover21_2 :
    Covers 2 b21.p b21.w (windows 2 9 b21.p b21.w gaps21_2).2 :=
  windows_cover (P := gaps21_2) (f := 9) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok21_2_43 : Cleared b21 (2,b43) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 576)
    cover21_2 fit43 (by decide +kernel)

def gaps21_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 6], [1, 10], [2, 1], [2, 2], [2, 3], [2, 4], [2, 6], [2, 7], [2, 8], [3, 1], [3, 2], [3, 3], [3, 4], [3, 8], [3, 9], [4, 1], [4, 2], [4, 3], [4, 7], [4, 10], [5, 1], [5, 5], [6, 1], [6, 4], [6, 9], [7, 4], [7, 8], [8, 2], [8, 3], [8, 5], [9, 1], [9, 4], [10, 3], [10, 6]]

theorem cover21_3 :
    Covers 3 b21.p b21.w (windows 3 9 b21.p b21.w gaps21_3).2 :=
  windows_cover (P := gaps21_3) (f := 9) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok21_3_66 : Cleared b21 (3,b66) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 866)
    cover21_3 fit66 (by decide +kernel)

theorem clean21 : Clean table b21 :=
  of_contacts (R := [(2,b43), (3,b66)]) (by decide +kernel) <|
    all_cons (ok21_2_43) <|
    all_cons (ok21_3_66) <|
    all_nil

def gaps22_2 : List (List ℕ) := [[1], [2], [3], [4], [5], [6], [7], [8], [9], [10]]

theorem cover22_2 :
    Covers 2 b22.p b22.w (windows 2 14 b22.p b22.w gaps22_2).2 :=
  windows_cover (P := gaps22_2) (f := 14) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok22_2_44 : Cleared b22 (2,b44) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 23044)
    cover22_2 fit44 (by decide +kernel)

def gaps22_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [2, 9], [2, 10], [3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9], [4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [4, 6], [4, 7], [4, 8], [4, 10], [5, 1], [5, 2], [5, 3], [5, 4], [5, 5], [5, 6], [5, 7], [5, 9], [6, 1], [6, 2], [6, 3], [6, 5], [6, 6], [6, 9], [7, 1], [7, 2], [7, 3], [7, 4], [7, 5], [7, 6], [7, 7], [7, 8], [8, 1], [8, 2], [8, 3], [8, 4], [9, 1], [9, 2], [9, 3], [9, 5], [9, 6], [10, 1], [10, 4]]

theorem cover22_3 :
    Covers 3 b22.p b22.w (windows 3 14 b22.p b22.w gaps22_3).2 :=
  windows_cover (P := gaps22_3) (f := 14) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok22_3_67 : Cleared b22 (3,b67) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 34569)
    cover22_3 fit67 (by decide +kernel)

theorem clean22 : Clean table b22 :=
  of_contacts (R := [(2,b44), (3,b67)]) (by decide +kernel) <|
    all_cons (ok22_2_44) <|
    all_cons (ok22_3_67) <|
    all_nil

def gaps23_2 : List (List ℕ) := [[1], [2], [3], [4], [5], [6], [7], [8], [9]]

theorem cover23_2 :
    Covers 2 b23.p b23.w (windows 2 11 b23.p b23.w gaps23_2).2 :=
  windows_cover (P := gaps23_2) (f := 11) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok23_2_45 : Cleared b23 (2,b45) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 2308)
    cover23_2 fit45 (by decide +kernel)

def gaps23_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 9], [2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7], [3, 9], [4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [4, 7], [5, 1], [5, 2], [5, 3], [5, 4], [5, 5], [5, 6], [5, 7], [5, 9], [6, 1], [6, 2], [6, 3], [6, 5], [6, 6], [6, 8], [7, 1], [7, 2], [7, 3], [7, 4], [7, 6], [7, 7], [8, 1], [8, 2], [9, 1], [9, 2], [9, 3], [9, 5]]

theorem cover23_3 :
    Covers 3 b23.p b23.w (windows 3 11 b23.p b23.w gaps23_3).2 :=
  windows_cover (P := gaps23_3) (f := 11) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok23_3_68 : Cleared b23 (3,b68) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 3465)
    cover23_3 fit68 (by decide +kernel)

theorem clean23 : Clean table b23 :=
  of_contacts (R := [(2,b45), (3,b68)]) (by decide +kernel) <|
    all_cons (ok23_2_45) <|
    all_cons (ok23_3_68) <|
    all_nil

def gaps24_2 : List (List ℕ) := [[1], [2], [3], [4], [5], [6], [7], [8], [9], [11], [12], [13], [14], [15], [16]]

theorem cover24_2 :
    Covers 2 b24.p b24.w (windows 2 16 b24.p b24.w gaps24_2).2 :=
  windows_cover (P := gaps24_2) (f := 16) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok24_2_46 : Cleared b24 (2,b46) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 92164)
    cover24_2 fit46 (by decide +kernel)

def gaps24_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [1, 11], [2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [2, 9], [2, 11], [3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9], [3, 11], [3, 13], [4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [4, 6], [4, 7], [4, 9], [4, 13], [4, 14], [4, 15], [5, 1], [5, 2], [5, 3], [5, 4], [5, 5], [5, 6], [5, 7], [5, 9], [5, 13], [5, 16], [6, 1], [6, 2], [6, 3], [6, 4], [6, 5], [6, 6], [6, 7], [6, 8], [7, 1], [7, 2], [7, 3], [7, 4], [7, 5], [7, 6], [7, 7], [7, 11], [7, 12], [8, 1], [8, 2], [8, 3], [8, 4], [9, 1], [9, 2], [9, 3], [9, 5], [9, 9], [11, 1], [11, 2], [11, 3], [11, 5], [12, 3], [13, 1], [13, 5], [13, 6], [14, 4], [15, 1], [16, 8]]

theorem cover24_3 :
    Covers 3 b24.p b24.w (windows 3 16 b24.p b24.w gaps24_3).2 :=
  windows_cover (P := gaps24_3) (f := 16) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok24_3_69 : Cleared b24 (3,b69) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 138249)
    cover24_3 fit69 (by decide +kernel)

theorem clean24 : Clean table b24 :=
  of_contacts (R := [(2,b46), (3,b69)]) (by decide +kernel) <|
    all_cons (ok24_2_46) <|
    all_cons (ok24_3_69) <|
    all_nil

end Greedy.Bands.Data
