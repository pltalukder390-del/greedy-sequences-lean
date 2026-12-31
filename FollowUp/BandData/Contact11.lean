module

public import FollowUp.BandData.Table

/-!
# Contacts for source rows 11 through 17

The certificate is explicit. The checks below use Lean reduction.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Greedy.Bands.Data

def gaps11_2 : List (List ℕ) := [[1], [2], [4], [5], [7], [8], [10], [11], [13], [14], [16]]

theorem cover11_2 :
    Covers 2 b11.p b11.w (windows 2 12 b11.p b11.w gaps11_2).2 :=
  windows_cover (P := gaps11_2) (f := 12) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok11_2_30 : Cleared b11 (2,b30) :=
  covers_avoids (l := 1) (u := 0) (v := 13) (h := 6148)
    cover11_2 fit30 (by decide +kernel)

def gaps11_3 : List (List ℕ) := [[1, 2], [1, 5], [1, 8], [1, 11], [1, 14], [2, 1], [2, 4], [2, 7], [2, 10], [2, 13], [2, 16], [4, 2], [4, 5], [4, 8], [4, 11], [4, 14], [5, 1], [5, 4], [5, 7], [5, 10], [5, 13], [7, 2], [7, 5], [7, 8], [8, 1], [8, 4], [8, 7], [8, 10], [10, 2], [10, 5], [10, 8], [11, 1], [11, 4], [11, 7], [13, 2], [13, 5], [14, 1], [16, 2]]

theorem cover11_3 :
    Covers 3 b11.p b11.w (windows 3 12 b11.p b11.w gaps11_3).2 :=
  windows_cover (P := gaps11_3) (f := 12) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok11_3_40 : Cleared b11 (3,b40) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 9225)
    cover11_3 fit40 (by decide +kernel)

theorem ok11_3_41 : Cleared b11 (3,b41) :=
  covers_avoids (l := 5) (u := 3) (v := 1) (h := 9225)
    cover11_3 fit41 (by decide +kernel)

theorem ok11_3_42 : Cleared b11 (3,b42) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 9225)
    cover11_3 fit42 (by decide +kernel)

def gaps11_4 : List (List ℕ) := [[1, 2, 1], [1, 2, 4], [1, 2, 7], [1, 2, 10], [1, 2, 13], [1, 2, 16], [1, 5, 1], [1, 5, 4], [1, 5, 7], [1, 5, 10], [1, 5, 13], [1, 8, 1], [1, 8, 4], [1, 8, 7], [1, 8, 10], [1, 11, 1], [1, 11, 4], [1, 11, 7], [1, 14, 1], [2, 1, 2], [2, 1, 5], [2, 1, 8], [2, 1, 11], [2, 1, 14], [2, 4, 2], [2, 4, 5], [2, 4, 8], [2, 4, 14], [2, 7, 2], [2, 7, 5], [2, 10, 2], [2, 10, 5], [2, 10, 8], [2, 13, 2], [2, 13, 5], [2, 16, 2], [4, 2, 1], [4, 2, 4], [4, 2, 7], [4, 2, 10], [4, 2, 13], [4, 5, 1], [4, 5, 7], [4, 5, 10], [4, 8, 1], [4, 8, 4], [4, 11, 1], [4, 14, 1], [5, 1, 2], [5, 1, 5], [5, 1, 8], [5, 1, 11], [5, 1, 14], [5, 4, 2], [5, 4, 5], [5, 4, 8], [5, 7, 2], [5, 7, 8], [5, 10, 2], [5, 13, 2], [7, 2, 1], [7, 2, 4], [7, 2, 7], [7, 5, 1], [7, 5, 4], [7, 8, 1], [7, 8, 4], [8, 1, 2], [8, 1, 5], [8, 1, 8], [8, 4, 2], [8, 4, 5], [8, 4, 11], [8, 7, 2], [8, 7, 5], [8, 10, 2], [10, 2, 1], [10, 2, 4], [10, 2, 7], [10, 5, 1], [10, 5, 4], [10, 8, 1], [11, 1, 2], [11, 1, 5], [11, 1, 8], [11, 4, 8], [11, 7, 5], [13, 2, 1], [13, 5, 1], [14, 1, 2], [14, 1, 11], [16, 2, 1]]

theorem cover11_4 :
    Covers 4 b11.p b11.w (windows 4 12 b11.p b11.w gaps11_4).2 :=
  windows_cover (P := gaps11_4) (f := 12) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok11_4_57 : Cleared b11 (4,b57) :=
  covers_avoids (l := 75) (u := 7) (v := 6) (h := 12307)
    cover11_4 fit57 (by decide +kernel)

theorem ok11_4_58 : Cleared b11 (4,b58) :=
  covers_avoids (l := 15) (u := 4) (v := 7) (h := 12307)
    cover11_4 fit58 (by decide +kernel)

theorem ok11_4_59 : Cleared b11 (4,b59) :=
  covers_avoids (l := 15) (u := 4) (v := 8) (h := 12307)
    cover11_4 fit59 (by decide +kernel)

def gaps11_5 : List (List ℕ) := [[1, 2, 1, 2], [1, 2, 1, 5], [1, 2, 1, 8], [1, 2, 1, 11], [1, 2, 1, 14], [1, 2, 4, 2], [1, 2, 4, 5], [1, 2, 4, 8], [1, 2, 4, 14], [1, 2, 7, 2], [1, 2, 10, 2], [1, 2, 10, 5], [1, 2, 10, 8], [1, 2, 13, 5], [1, 2, 16, 2], [1, 5, 1, 2], [1, 5, 1, 5], [1, 5, 1, 11], [1, 5, 4, 2], [1, 5, 4, 5], [1, 5, 4, 8], [1, 5, 7, 2], [1, 5, 7, 8], [1, 5, 10, 2], [1, 5, 13, 2], [1, 8, 1, 2], [1, 8, 1, 8], [1, 8, 4, 2], [1, 8, 4, 5], [1, 8, 4, 11], [1, 8, 7, 2], [1, 8, 7, 5], [1, 8, 10, 2], [1, 11, 1, 2], [1, 11, 1, 5], [1, 11, 1, 8], [1, 11, 4, 8], [1, 11, 7, 5], [1, 14, 1, 2], [1, 14, 1, 11], [2, 1, 2, 1], [2, 1, 2, 4], [2, 1, 2, 7], [2, 1, 2, 10], [2, 1, 2, 13], [2, 1, 5, 1], [2, 1, 5, 4], [2, 1, 5, 7], [2, 1, 5, 10], [2, 1, 5, 13], [2, 1, 8, 1], [2, 1, 8, 4], [2, 1, 8, 7], [2, 1, 8, 10], [2, 1, 11, 1], [2, 1, 11, 4], [2, 1, 14, 1], [2, 4, 2, 1], [2, 4, 2, 10], [2, 4, 5, 1], [2, 4, 5, 7], [2, 4, 5, 10], [2, 4, 8, 1], [2, 4, 8, 4], [2, 4, 14, 1], [2, 7, 2, 1], [2, 7, 2, 4], [2, 7, 2, 7], [2, 7, 5, 1], [2, 7, 5, 4], [2, 10, 2, 4], [2, 10, 2, 7], [2, 10, 5, 1], [2, 10, 5, 4], [2, 10, 8, 1], [2, 13, 2, 1], [2, 13, 5, 1], [2, 16, 2, 1], [4, 2, 1, 2], [4, 2, 1, 5], [4, 2, 1, 8], [4, 2, 1, 11], [4, 2, 1, 14], [4, 2, 4, 8], [4, 2, 7, 2], [4, 2, 10, 2], [4, 2, 13, 2], [4, 5, 1, 2], [4, 5, 1, 8], [4, 5, 1, 14], [4, 5, 7, 2], [4, 5, 10, 2], [4, 8, 1, 2], [4, 8, 1, 5], [4, 8, 1, 8], [4, 8, 4, 2], [4, 11, 1, 2], [4, 14, 1, 2], [5, 1, 2, 1], [5, 1, 2, 4], [5, 1, 2, 10], [5, 1, 5, 1], [5, 1, 8, 1], [5, 1, 8, 4], [5, 1, 11, 1], [5, 1, 11, 7], [5, 1, 14, 1], [5, 4, 2, 1], [5, 4, 2, 7], [5, 4, 5, 1], [5, 4, 8, 1], [5, 7, 2, 1], [5, 7, 2, 7], [5, 7, 8, 1], [5, 7, 8, 4], [5, 10, 2, 1], [5, 13, 2, 1], [7, 2, 1, 2], [7, 2, 1, 5], [7, 2, 1, 8], [7, 2, 4, 5], [7, 2, 4, 8], [7, 2, 7, 2], [7, 2, 7, 5], [7, 5, 1, 2], [7, 5, 1, 8], [7, 5, 4, 2], [7, 5, 4, 8], [7, 8, 1, 2], [7, 8, 4, 11], [8, 1, 2, 1], [8, 1, 2, 4], [8, 1, 2, 10], [8, 1, 2, 16], [8, 1, 5, 1], [8, 1, 5, 7], [8, 1, 5, 13], [8, 1, 8, 4], [8, 1, 8, 10], [8, 4, 2, 1], [8, 4, 2, 4], [8, 4, 2, 13], [8, 4, 5, 1], [8, 4, 11, 1], [8, 7, 2, 4], [8, 7, 5, 1], [8, 10, 2, 1], [10, 2, 1, 2], [10, 2, 1, 5], [10, 2, 4, 8], [10, 2, 7, 2], [10, 5, 1, 2], [10, 5, 4, 2], [10, 8, 1, 2], [10, 8, 1, 8], [11, 1, 2, 1], [11, 1, 2, 4], [11, 1, 5, 4], [11, 1, 8, 1], [11, 4, 8, 1], [11, 7, 5, 4], [13, 2, 1, 2], [13, 2, 1, 5], [13, 5, 1, 2], [13, 5, 1, 8], [14, 1, 2, 1], [14, 1, 2, 4], [14, 1, 2, 7], [14, 1, 11, 1], [16, 2, 1, 2], [16, 2, 1, 8]]

theorem cover11_5 :
    Covers 5 b11.p b11.w (windows 5 12 b11.p b11.w gaps11_5).2 :=
  windows_cover (P := gaps11_5) (f := 12) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok11_5_69 : Cleared b11 (5,b69) :=
  covers_avoids (l := 9) (u := 4) (v := 1) (h := 15390)
    cover11_5 fit69 (by decide +kernel)

theorem ok11_5_70 : Cleared b11 (5,b70) :=
  covers_avoids (l := 3) (u := 2) (v := 1) (h := 15390)
    cover11_5 fit70 (by decide +kernel)

theorem ok11_5_71 : Cleared b11 (5,b71) :=
  covers_avoids (l := 3) (u := 2) (v := 1) (h := 15390)
    cover11_5 fit71 (by decide +kernel)

theorem ok11_5_72 : Cleared b11 (5,b72) :=
  covers_avoids (l := 21) (u := 5) (v := 1) (h := 15390)
    cover11_5 fit72 (by decide +kernel)

theorem clean11 : Clean table b11 :=
  of_contacts (R := [(2,b30), (3,b40), (3,b41), (3,b42), (4,b57), (4,b58), (4,b59), (5,b69), (5,b70), (5,b71), (5,b72)]) (by decide +kernel) <|
    all_cons (ok11_2_30) <|
    all_cons (ok11_3_40) <|
    all_cons (ok11_3_41) <|
    all_cons (ok11_3_42) <|
    all_cons (ok11_4_57) <|
    all_cons (ok11_4_58) <|
    all_cons (ok11_4_59) <|
    all_cons (ok11_5_69) <|
    all_cons (ok11_5_70) <|
    all_cons (ok11_5_71) <|
    all_cons (ok11_5_72) <|
    all_nil

def gaps12_2 : List (List ℕ) := [[1], [2], [4], [5], [7], [8], [10]]

theorem cover12_2 :
    Covers 2 b12.p b12.w (windows 2 8 b12.p b12.w gaps12_2).2 :=
  windows_cover (P := gaps12_2) (f := 8) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok12_2_30 : Cleared b12 (2,b30) :=
  covers_avoids (l := 1) (u := 0) (v := 9) (h := 388)
    cover12_2 fit30 (by decide +kernel)

def gaps12_3 : List (List ℕ) := [[1, 2], [1, 5], [1, 8], [2, 1], [2, 4], [2, 7], [2, 10], [4, 2], [5, 1], [5, 4], [5, 7], [7, 2], [7, 5], [7, 8], [8, 1], [8, 7], [10, 5]]

theorem cover12_3 :
    Covers 3 b12.p b12.w (windows 3 8 b12.p b12.w gaps12_3).2 :=
  windows_cover (P := gaps12_3) (f := 8) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok12_3_43 : Cleared b12 (3,b43) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 585)
    cover12_3 fit43 (by decide +kernel)

def gaps12_4 : List (List ℕ) := [[1, 2, 1], [1, 2, 4], [1, 2, 10], [1, 5, 1], [1, 5, 7], [1, 8, 1], [1, 8, 7], [2, 1, 2], [2, 1, 5], [2, 1, 8], [2, 4, 2], [2, 7, 2], [2, 7, 5], [2, 10, 5], [4, 2, 1], [4, 2, 4], [4, 2, 7], [5, 1, 2], [5, 1, 5], [5, 4, 2], [5, 7, 2], [5, 7, 5], [5, 7, 8], [7, 2, 1], [7, 5, 1], [7, 5, 4], [7, 5, 7], [7, 8, 1], [8, 1, 2], [8, 7, 5], [10, 5, 4]]

theorem cover12_4 :
    Covers 4 b12.p b12.w (windows 4 8 b12.p b12.w gaps12_4).2 :=
  windows_cover (P := gaps12_4) (f := 8) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok12_4_59 : Cleared b12 (4,b59) :=
  covers_avoids (l := 15) (u := 4) (v := 4) (h := 787)
    cover12_4 fit59 (by decide +kernel)

theorem ok12_4_60 : Cleared b12 (4,b60) :=
  covers_avoids (l := 5) (u := 3) (v := 3) (h := 787)
    cover12_4 fit60 (by decide +kernel)

def gaps12_5 : List (List ℕ) := [[1, 2, 1, 2], [1, 2, 1, 5], [1, 2, 1, 8], [1, 2, 4, 2], [1, 2, 10, 5], [1, 5, 1, 2], [1, 5, 1, 5], [1, 5, 7, 5], [1, 5, 7, 8], [1, 8, 1, 2], [1, 8, 7, 5], [2, 1, 2, 1], [2, 1, 2, 4], [2, 1, 5, 1], [2, 1, 5, 7], [2, 1, 8, 1], [2, 1, 8, 7], [2, 4, 2, 1], [2, 4, 2, 4], [2, 4, 2, 7], [2, 7, 2, 1], [2, 7, 5, 7], [2, 10, 5, 4], [4, 2, 1, 2], [4, 2, 1, 5], [4, 2, 4, 2], [4, 2, 7, 2], [4, 2, 7, 5], [5, 1, 2, 4], [5, 1, 2, 10], [5, 1, 5, 1], [5, 1, 5, 7], [5, 4, 2, 1], [5, 4, 2, 7], [5, 7, 2, 1], [5, 7, 5, 4], [5, 7, 8, 1], [7, 2, 1, 2], [7, 2, 1, 8], [7, 5, 1, 2], [7, 5, 4, 2], [7, 5, 7, 2], [7, 8, 1, 2], [8, 1, 2, 1], [8, 7, 5, 1], [10, 5, 4, 2]]

theorem cover12_5 :
    Covers 5 b12.p b12.w (windows 5 8 b12.p b12.w gaps12_5).2 :=
  windows_cover (P := gaps12_5) (f := 8) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok12_5_73 : Cleared b12 (5,b73) :=
  covers_avoids (l := 84) (u := 7) (v := 1) (h := 990)
    cover12_5 fit73 (by decide +kernel)

theorem clean12 : Clean table b12 :=
  of_contacts (R := [(2,b30), (3,b43), (4,b59), (4,b60), (5,b73)]) (by decide +kernel) <|
    all_cons (ok12_2_30) <|
    all_cons (ok12_3_43) <|
    all_cons (ok12_4_59) <|
    all_cons (ok12_4_60) <|
    all_cons (ok12_5_73) <|
    all_nil

def gaps13_2 : List (List ℕ) := [[1], [2], [4], [5], [7], [8], [16], [17]]

theorem cover13_2 :
    Covers 2 b13.p b13.w (windows 2 9 b13.p b13.w gaps13_2).2 :=
  windows_cover (P := gaps13_2) (f := 9) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok13_2_30 : Cleared b13 (2,b30) :=
  covers_avoids (l := 1) (u := 0) (v := 10) (h := 769)
    cover13_2 fit30 (by decide +kernel)

def gaps13_3 : List (List ℕ) := [[1, 2], [1, 5], [1, 8], [1, 17], [2, 1], [2, 4], [4, 5], [4, 8], [5, 1], [5, 4], [5, 7], [5, 16], [7, 2], [8, 1], [16, 5], [17, 1]]

theorem cover13_3 :
    Covers 3 b13.p b13.w (windows 3 9 b13.p b13.w gaps13_3).2 :=
  windows_cover (P := gaps13_3) (f := 9) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok13_3_44 : Cleared b13 (3,b44) :=
  covers_avoids (l := 20) (u := 5) (v := 1) (h := 1166)
    cover13_3 fit44 (by decide +kernel)

theorem ok13_3_45 : Cleared b13 (3,b45) :=
  covers_avoids (l := 2) (u := 1) (v := 1) (h := 1166)
    cover13_3 fit45 (by decide +kernel)

theorem ok13_3_46 : Cleared b13 (3,b46) :=
  covers_avoids (l := 80) (u := 7) (v := 1) (h := 1166)
    cover13_3 fit46 (by decide +kernel)

def gaps13_4 : List (List ℕ) := [[1, 2, 4], [1, 5, 1], [1, 5, 4], [1, 5, 7], [1, 5, 16], [1, 8, 1], [1, 17, 1], [2, 1, 5], [2, 4, 8], [4, 5, 1], [4, 8, 1], [5, 1, 2], [5, 1, 5], [5, 1, 8], [5, 4, 5], [5, 7, 2], [5, 16, 5], [7, 2, 1], [8, 1, 5], [8, 1, 17], [16, 5, 1], [17, 1, 5]]

theorem cover13_4 :
    Covers 4 b13.p b13.w (windows 4 9 b13.p b13.w gaps13_4).2 :=
  windows_cover (P := gaps13_4) (f := 9) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok13_4_60 : Cleared b13 (4,b60) :=
  covers_avoids (l := 5) (u := 3) (v := 4) (h := 1564)
    cover13_4 fit60 (by decide +kernel)

theorem ok13_4_61 : Cleared b13 (4,b61) :=
  covers_avoids (l := 25) (u := 5) (v := 1) (h := 1564)
    cover13_4 fit61 (by decide +kernel)

theorem ok13_4_62 : Cleared b13 (4,b62) :=
  covers_avoids (l := 1) (u := 0) (v := 11) (h := 1564)
    cover13_4 fit62 (by decide +kernel)

def gaps13_5 : List (List ℕ) := [[1, 2, 4, 8], [1, 5, 1, 2], [1, 5, 1, 5], [1, 5, 1, 8], [1, 5, 4, 5], [1, 5, 7, 2], [1, 5, 16, 5], [1, 8, 1, 5], [1, 8, 1, 17], [1, 17, 1, 5], [2, 1, 5, 1], [2, 1, 5, 4], [2, 4, 8, 1], [4, 5, 1, 5], [4, 8, 1, 5], [5, 1, 2, 4], [5, 1, 5, 1], [5, 1, 5, 4], [5, 1, 5, 7], [5, 1, 5, 16], [5, 1, 8, 1], [5, 4, 5, 1], [5, 7, 2, 1], [5, 16, 5, 1], [7, 2, 1, 5], [8, 1, 5, 1], [8, 1, 5, 7], [8, 1, 17, 1], [16, 5, 1, 5], [17, 1, 5, 4]]

theorem cover13_5 :
    Covers 5 b13.p b13.w (windows 5 9 b13.p b13.w gaps13_5).2 :=
  windows_cover (P := gaps13_5) (f := 9) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok13_5_74 : Cleared b13 (5,b74) :=
  covers_avoids (l := 42) (u := 6) (v := 1) (h := 1967)
    cover13_5 fit74 (by decide +kernel)

theorem ok13_5_75 : Cleared b13 (5,b75) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 1967)
    cover13_5 fit75 (by decide +kernel)

theorem ok13_5_76 : Cleared b13 (5,b76) :=
  covers_avoids (l := 21) (u := 5) (v := 1) (h := 1967)
    cover13_5 fit76 (by decide +kernel)

theorem clean13 : Clean table b13 :=
  of_contacts (R := [(2,b30), (3,b44), (3,b45), (3,b46), (4,b60), (4,b61), (4,b62), (5,b74), (5,b75), (5,b76)]) (by decide +kernel) <|
    all_cons (ok13_2_30) <|
    all_cons (ok13_3_44) <|
    all_cons (ok13_3_45) <|
    all_cons (ok13_3_46) <|
    all_cons (ok13_4_60) <|
    all_cons (ok13_4_61) <|
    all_cons (ok13_4_62) <|
    all_cons (ok13_5_74) <|
    all_cons (ok13_5_75) <|
    all_cons (ok13_5_76) <|
    all_nil

def gaps14_2 : List (List ℕ) := [[1], [2], [6]]

theorem cover14_2 :
    Covers 2 b14.p b14.w (windows 2 7 b14.p b14.w gaps14_2).2 :=
  windows_cover (P := gaps14_2) (f := 7) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok14_2_31 : Cleared b14 (2,b31) :=
  covers_avoids (l := 27) (u := 5) (v := 1) (h := 259)
    cover14_2 fit31 (by decide +kernel)

def gaps14_3 : List (List ℕ) := [[1, 2], [1, 6], [2, 1], [2, 2], [2, 6], [6, 1], [6, 2]]

theorem cover14_3 :
    Covers 3 b14.p b14.w (windows 3 7 b14.p b14.w gaps14_3).2 :=
  windows_cover (P := gaps14_3) (f := 7) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok14_3_47 : Cleared b14 (3,b47) :=
  covers_avoids (l := 80) (u := 7) (v := 1) (h := 392)
    cover14_3 fit47 (by decide +kernel)

theorem ok14_3_48 : Cleared b14 (3,b48) :=
  covers_avoids (l := 80) (u := 7) (v := 1) (h := 392)
    cover14_3 fit48 (by decide +kernel)

theorem ok14_3_49 : Cleared b14 (3,b49) :=
  covers_avoids (l := 80) (u := 7) (v := 1) (h := 392)
    cover14_3 fit49 (by decide +kernel)

theorem ok14_3_50 : Cleared b14 (3,b50) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 392)
    cover14_3 fit50 (by decide +kernel)

def gaps14_4 : List (List ℕ) := [[1, 2, 1], [1, 2, 2], [1, 2, 6], [1, 6, 2], [2, 1, 2], [2, 1, 6], [2, 2, 1], [2, 6, 1], [6, 1, 2], [6, 2, 1]]

theorem cover14_4 :
    Covers 4 b14.p b14.w (windows 4 7 b14.p b14.w gaps14_4).2 :=
  windows_cover (P := gaps14_4) (f := 7) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok14_4_63 : Cleared b14 (4,b63) :=
  covers_avoids (l := 27) (u := 5) (v := 1) (h := 527)
    cover14_4 fit63 (by decide +kernel)

theorem ok14_4_64 : Cleared b14 (4,b64) :=
  covers_avoids (l := 135) (u := 8) (v := 1) (h := 527)
    cover14_4 fit64 (by decide +kernel)

theorem ok14_4_65 : Cleared b14 (4,b65) :=
  covers_avoids (l := 27) (u := 5) (v := 1) (h := 527)
    cover14_4 fit65 (by decide +kernel)

def gaps14_5 : List (List ℕ) := [[1, 2, 1, 2], [1, 2, 1, 6], [1, 2, 2, 1], [1, 2, 6, 1], [1, 6, 2, 1], [2, 1, 2, 1], [2, 1, 2, 2], [2, 1, 2, 6], [2, 1, 6, 2], [2, 2, 1, 2], [2, 6, 1, 2], [6, 1, 2, 1], [6, 2, 1, 2]]

theorem cover14_5 :
    Covers 5 b14.p b14.w (windows 5 7 b14.p b14.w gaps14_5).2 :=
  windows_cover (P := gaps14_5) (f := 7) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok14_5_77 : Cleared b14 (5,b77) :=
  covers_avoids (l := 1) (u := 0) (v := 9) (h := 663)
    cover14_5 fit77 (by decide +kernel)

theorem clean14 : Clean table b14 :=
  of_contacts (R := [(2,b31), (3,b47), (3,b48), (3,b49), (3,b50), (4,b63), (4,b64), (4,b65), (5,b77)]) (by decide +kernel) <|
    all_cons (ok14_2_31) <|
    all_cons (ok14_3_47) <|
    all_cons (ok14_3_48) <|
    all_cons (ok14_3_49) <|
    all_cons (ok14_3_50) <|
    all_cons (ok14_4_63) <|
    all_cons (ok14_4_64) <|
    all_cons (ok14_4_65) <|
    all_cons (ok14_5_77) <|
    all_nil

def gaps15_2 : List (List ℕ) := [[1], [2], [3]]

theorem cover15_2 :
    Covers 2 b15.p b15.w (windows 2 3 b15.p b15.w gaps15_2).2 :=
  windows_cover (P := gaps15_2) (f := 3) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok15_2_32 : Cleared b15 (2,b32) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 15)
    cover15_2 fit32 (by decide +kernel)

def gaps15_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [2, 1], [3, 1]]

theorem cover15_3 :
    Covers 3 b15.p b15.w (windows 3 3 b15.p b15.w gaps15_3).2 :=
  windows_cover (P := gaps15_3) (f := 3) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok15_3_51 : Cleared b15 (3,b51) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 24)
    cover15_3 fit51 (by decide +kernel)

def gaps15_4 : List (List ℕ) := [[1, 1, 3], [1, 2, 1], [1, 3, 1], [2, 1, 1], [3, 1, 2]]

theorem cover15_4 :
    Covers 4 b15.p b15.w (windows 4 3 b15.p b15.w gaps15_4).2 :=
  windows_cover (P := gaps15_4) (f := 3) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok15_4_66 : Cleared b15 (4,b66) :=
  covers_avoids (l := 27) (u := 5) (v := 1) (h := 34)
    cover15_4 fit66 (by decide +kernel)

def gaps15_5 : List (List ℕ) := [[1, 1, 3, 1], [1, 2, 1, 1], [1, 3, 1, 2], [2, 1, 1, 3], [3, 1, 2, 1]]

theorem cover15_5 :
    Covers 5 b15.p b15.w (windows 5 3 b15.p b15.w gaps15_5).2 :=
  windows_cover (P := gaps15_5) (f := 3) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok15_5_77 : Cleared b15 (5,b77) :=
  covers_avoids (l := 1) (u := 0) (v := 5) (h := 47)
    cover15_5 fit77 (by decide +kernel)

theorem clean15 : Clean table b15 :=
  of_contacts (R := [(2,b32), (3,b51), (4,b66), (5,b77)]) (by decide +kernel) <|
    all_cons (ok15_2_32) <|
    all_cons (ok15_3_51) <|
    all_cons (ok15_4_66) <|
    all_cons (ok15_5_77) <|
    all_nil

def gaps16_2 : List (List ℕ) := [[1], [2], [3]]

theorem cover16_2 :
    Covers 2 b16.p b16.w (windows 2 4 b16.p b16.w gaps16_2).2 :=
  windows_cover (P := gaps16_2) (f := 4) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok16_2_33 : Cleared b16 (2,b33) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 32)
    cover16_2 fit33 (by decide +kernel)

theorem ok16_2_34 : Cleared b16 (2,b34) :=
  covers_avoids (l := 720) (u := 10) (v := 1) (h := 32)
    cover16_2 fit34 (by decide +kernel)

theorem ok16_2_35 : Cleared b16 (2,b35) :=
  covers_avoids (l := 720) (u := 10) (v := 1) (h := 32)
    cover16_2 fit35 (by decide +kernel)

theorem ok16_2_36 : Cleared b16 (2,b36) :=
  covers_avoids (l := 720) (u := 10) (v := 1) (h := 32)
    cover16_2 fit36 (by decide +kernel)

theorem ok16_2_37 : Cleared b16 (2,b37) :=
  covers_avoids (l := 720) (u := 10) (v := 1) (h := 32)
    cover16_2 fit37 (by decide +kernel)

theorem ok16_2_38 : Cleared b16 (2,b38) :=
  covers_avoids (l := 1260) (u := 11) (v := 1) (h := 32)
    cover16_2 fit38 (by decide +kernel)

def gaps16_3 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [2, 1], [2, 2], [3, 1]]

theorem cover16_3 :
    Covers 3 b16.p b16.w (windows 3 4 b16.p b16.w gaps16_3).2 :=
  windows_cover (P := gaps16_3) (f := 4) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok16_3_52 : Cleared b16 (3,b52) :=
  covers_avoids (l := 1) (u := 0) (v := 4) (h := 49)
    cover16_3 fit52 (by decide +kernel)

theorem ok16_3_53 : Cleared b16 (3,b53) :=
  covers_avoids (l := 240) (u := 8) (v := 1) (h := 49)
    cover16_3 fit53 (by decide +kernel)

theorem ok16_3_54 : Cleared b16 (3,b54) :=
  covers_avoids (l := 1200) (u := 11) (v := 1) (h := 49)
    cover16_3 fit54 (by decide +kernel)

theorem ok16_3_55 : Cleared b16 (3,b55) :=
  covers_avoids (l := 240) (u := 8) (v := 1) (h := 49)
    cover16_3 fit55 (by decide +kernel)

theorem ok16_3_56 : Cleared b16 (3,b56) :=
  covers_avoids (l := 1) (u := 0) (v := 4) (h := 49)
    cover16_3 fit56 (by decide +kernel)

def gaps16_4 : List (List ℕ) := [[1, 1, 1], [1, 1, 3], [1, 2, 2], [1, 3, 1], [2, 1, 3], [2, 2, 1], [3, 1, 1], [3, 1, 2]]

theorem cover16_4 :
    Covers 4 b16.p b16.w (windows 4 4 b16.p b16.w gaps16_4).2 :=
  windows_cover (P := gaps16_4) (f := 4) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok16_4_67 : Cleared b16 (4,b67) :=
  covers_avoids (l := 540) (u := 10) (v := 1) (h := 67)
    cover16_4 fit67 (by decide +kernel)

theorem ok16_4_68 : Cleared b16 (4,b68) :=
  covers_avoids (l := 54) (u := 6) (v := 1) (h := 67)
    cover16_4 fit68 (by decide +kernel)

theorem ok16_4_69 : Cleared b16 (4,b69) :=
  covers_avoids (l := 2160) (u := 12) (v := 1) (h := 67)
    cover16_4 fit69 (by decide +kernel)

theorem ok16_4_70 : Cleared b16 (4,b70) :=
  covers_avoids (l := 720) (u := 10) (v := 1) (h := 67)
    cover16_4 fit70 (by decide +kernel)

theorem ok16_4_71 : Cleared b16 (4,b71) :=
  covers_avoids (l := 720) (u := 10) (v := 1) (h := 67)
    cover16_4 fit71 (by decide +kernel)

theorem ok16_4_72 : Cleared b16 (4,b72) :=
  covers_avoids (l := 5040) (u := 13) (v := 1) (h := 67)
    cover16_4 fit72 (by decide +kernel)

theorem ok16_4_73 : Cleared b16 (4,b73) :=
  covers_avoids (l := 1260) (u := 11) (v := 1) (h := 67)
    cover16_4 fit73 (by decide +kernel)

theorem clean16 : Clean table b16 :=
  of_contacts (R := [(2,b33), (2,b34), (2,b35), (2,b36), (2,b37), (2,b38), (3,b52), (3,b53), (3,b54), (3,b55), (3,b56), (4,b67), (4,b68), (4,b69), (4,b70), (4,b71), (4,b72), (4,b73)]) (by decide +kernel) <|
    all_cons (ok16_2_33) <|
    all_cons (ok16_2_34) <|
    all_cons (ok16_2_35) <|
    all_cons (ok16_2_36) <|
    all_cons (ok16_2_37) <|
    all_cons (ok16_2_38) <|
    all_cons (ok16_3_52) <|
    all_cons (ok16_3_53) <|
    all_cons (ok16_3_54) <|
    all_cons (ok16_3_55) <|
    all_cons (ok16_3_56) <|
    all_cons (ok16_4_67) <|
    all_cons (ok16_4_68) <|
    all_cons (ok16_4_69) <|
    all_cons (ok16_4_70) <|
    all_cons (ok16_4_71) <|
    all_cons (ok16_4_72) <|
    all_cons (ok16_4_73) <|
    all_nil

def gaps17_2 : List (List ℕ) := [[1]]

theorem cover17_2 :
    Covers 2 b17.p b17.w (windows 2 0 b17.p b17.w gaps17_2).2 :=
  windows_cover (P := gaps17_2) (f := 0) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok17_2_39 : Cleared b17 (2,b39) :=
  covers_avoids (l := 1) (u := 0) (v := 1) (h := 2)
    cover17_2 fit39 (by decide +kernel)

def gaps17_3 : List (List ℕ) := [[1, 1]]

theorem cover17_3 :
    Covers 3 b17.p b17.w (windows 3 0 b17.p b17.w gaps17_3).2 :=
  windows_cover (P := gaps17_3) (f := 0) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok17_3_57 : Cleared b17 (3,b57) :=
  covers_avoids (l := 9600) (u := 14) (v := 1) (h := 4)
    cover17_3 fit57 (by decide +kernel)

theorem ok17_3_58 : Cleared b17 (3,b58) :=
  covers_avoids (l := 960) (u := 10) (v := 1) (h := 4)
    cover17_3 fit58 (by decide +kernel)

theorem ok17_3_59 : Cleared b17 (3,b59) :=
  covers_avoids (l := 480) (u := 9) (v := 1) (h := 4)
    cover17_3 fit59 (by decide +kernel)

theorem ok17_3_60 : Cleared b17 (3,b60) :=
  covers_avoids (l := 320) (u := 9) (v := 1) (h := 4)
    cover17_3 fit60 (by decide +kernel)

theorem ok17_3_61 : Cleared b17 (3,b61) :=
  covers_avoids (l := 12800) (u := 14) (v := 1) (h := 4)
    cover17_3 fit61 (by decide +kernel)

theorem ok17_3_62 : Cleared b17 (3,b62) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 4)
    cover17_3 fit62 (by decide +kernel)

def gaps17_4 : List (List ℕ) := [[1, 1, 1]]

theorem cover17_4 :
    Covers 4 b17.p b17.w (windows 4 0 b17.p b17.w gaps17_4).2 :=
  windows_cover (P := gaps17_4) (f := 0) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem ok17_4_74 : Cleared b17 (4,b74) :=
  covers_avoids (l := 20160) (u := 15) (v := 1) (h := 7)
    cover17_4 fit74 (by decide +kernel)

theorem ok17_4_75 : Cleared b17 (4,b75) :=
  covers_avoids (l := 480) (u := 9) (v := 1) (h := 7)
    cover17_4 fit75 (by decide +kernel)

theorem ok17_4_76 : Cleared b17 (4,b76) :=
  covers_avoids (l := 10080) (u := 14) (v := 1) (h := 7)
    cover17_4 fit76 (by decide +kernel)

theorem ok17_4_77 : Cleared b17 (4,b77) :=
  covers_avoids (l := 1) (u := 0) (v := 2) (h := 7)
    cover17_4 fit77 (by decide +kernel)

theorem clean17 : Clean table b17 :=
  of_contacts (R := [(2,b39), (3,b57), (3,b58), (3,b59), (3,b60), (3,b61), (3,b62), (4,b74), (4,b75), (4,b76), (4,b77)]) (by decide +kernel) <|
    all_cons (ok17_2_39) <|
    all_cons (ok17_3_57) <|
    all_cons (ok17_3_58) <|
    all_cons (ok17_3_59) <|
    all_cons (ok17_3_60) <|
    all_cons (ok17_3_61) <|
    all_cons (ok17_3_62) <|
    all_cons (ok17_4_74) <|
    all_cons (ok17_4_75) <|
    all_cons (ok17_4_76) <|
    all_cons (ok17_4_77) <|
    all_nil

end Greedy.Bands.Data
