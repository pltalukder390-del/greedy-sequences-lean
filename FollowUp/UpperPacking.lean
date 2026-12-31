module

public import FollowUp.UpperStripes

/-!
# Two different repetition periods and the shared middle strip
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

variable {A : Finset ℕ}

theorem center_split (A : Finset ℕ) (N d : ℕ) :
    saving A central N d 27 32 =
      narrow A N d + middle A N (d*4) + wide A N (d*16) := by
  rw [stripe_saving _ _ _ _ _ _ (by decide)]
  unfold central middle narrow wide
  rw [slide_stripe A N d 4 81 96 324 384 (by decide) (by decide) (by decide),
      slide_stripe A N d 4 108 128 432 512 (by decide) (by decide) (by decide),
      slide_stripe A N d 16 27 32 432 512 (by decide) (by decide) (by decide)]
  norm_num
  omega

/-- The two contributions in the strip [384,432) of the second layer
both have coefficient one, whereas the total allowance there is two. -/
theorem side_split (A : Finset ℕ) (N d : ℕ) :
    saving A lower N d 24 27 + saving A higher N d 32 36 ≤
      2*(sides A N d + sides A N (d*4) + sides A N (d*16)) := by
  rw [stripe_saving _ _ _ _ _ _ (by decide),stripe_saving _ _ _ _ _ _ (by decide)]
  unfold lower higher sides
  rw [slide_stripe A N d 4 72 81 288 324 (by decide) (by decide) (by decide),
      slide_stripe A N d 4 96 108 384 432 (by decide) (by decide) (by decide),
      slide_stripe A N d 4 128 144 512 576 (by decide) (by decide) (by decide),
      slide_stripe A N d 16 24 27 384 432 (by decide) (by decide) (by decide),
      slide_stripe A N d 16 32 36 512 576 (by decide) (by decide) (by decide)]
  norm_num
  omega

theorem center_pack (mid : Local central) (good : Free A) (N d : ℕ) (hd : 0 < d) :
    10*N ≤ 1728*d*(narrow A N d + middle A N (d*4) + wide A N (d*16)) + 52992*d := by
  have a := mid.rounded good (by decide) 27 5 N (576*d) (by omega) (by decide)
  change 2*(5*N) ≤ 576*d*(3*saving A central N d 27 32 + 2*(44+2)) at a
  rw [center_split] at a
  linarith only [a]

theorem side_pack (lo : Local lower) (hi : Local higher)
    (good : Free A) (N d : ℕ) (hd : 0 < d) :
    224*N ≤ 34560*d*(sides A N d + sides A N (d*4) + sides A N (d*16)) + 1620864*d := by
  have a := lo.rounded good (by decide) 24 3 N (576*d) (by omega) (by decide)
  have b := hi.rounded good (by decide) 32 4 N (576*d) (by omega) (by decide)
  change 14*(3*N) ≤ 576*d*(15*saving A lower N d 24 27 + 14*(46+2)) at a
  change 7*(4*N) ≤ 576*d*(6*saving A higher N d 32 36 + 7*(40+2)) at b
  have h := Nat.mul_le_mul_left d (side_split A N d)
  linarith only [a,b,h]

end Greedy.Upper
