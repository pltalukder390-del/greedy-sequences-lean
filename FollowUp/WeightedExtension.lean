module

public import FollowUp.WeightedLine

/-!
# Clearing both output shifts on a periodic tail

For slopes s and t the shift stP suffices, without a coprimality
assumption. This also covers pairs with the same slope.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive.Lift
open Several Thirds Weighted

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {F G : Form} {i x : ℤ} {s t : ℕ}
variable (p : Lift a b)
include p

theorem shift_score (F : Form) (i : ℤ) (n : ℕ) :
    At F b (i+p.H*(n:ℤ)) = At F b i + F.slope*(p.P*n) := by
  rw [At,At,← score_const F,← score_add]
  apply score_same
  intro j _
  rw [add_right_comm i,p.move]

theorem same_score (F : Form) (hi : 0 ≤ i) :
    At F b i = F.value a (p.u+i.toNat) := by
  rw [At,natural]
  apply score_same
  intro j _
  rw [p.later (by omega),show p.u+(i+(j:ℤ)).toNat=p.u+i.toNat+j by omega]

theorem excludes_score (f : Rule F) (fs : F.slope=s) (no : ∀ t u, F.value a t ≠ a u)
    (k i : ℤ) : At F b k ≠ b i := by
  intro eq
  obtain ⟨n,hk⟩ := p.distance (min k i)
  have rise := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ s by have := f.large; omega)
    (Int.natCast_nonneg n)
  have hi : 0 ≤ i+p.H*(↑(s*n:ℕ):ℤ) := by
    rw [Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (show (n:ℤ) ≤ s*(n:ℤ) by omega)
      (Int.natCast_nonneg p.H)
    omega
  have v := p.same_score F (show 0 ≤ k+p.H*(n:ℤ) by omega)
  rw [p.shift_score,eq,fs] at v
  apply no (p.u+(k+p.H*(n:ℤ)).toNat) (p.u+(i+p.H*(↑(s*n:ℕ):ℤ)).toNat)
  rw [← v,← p.later hi,p.move,Nat.cast_mul]
  ring

theorem pull_score (f : Rule F) (inc : StrictMono a) (n : ℕ)
    (hi : F.value a p.u < x+F.slope*(p.P*n))
    (out : Output F a (x+F.slope*(p.P*n))) : Produces F b x := by
  obtain ⟨k,eq⟩ := out
  have late := (f.ordered inc).lt_iff_lt.mp (hi.trans_eq eq.symm)
  let j : ℤ := k-p.u
  have v := p.same_score F (show 0 ≤ j by unfold j; omega)
  rw [show p.u+j.toNat=k by unfold j; omega,eq] at v
  refine ⟨j-p.H*n,?_⟩
  have q := p.shift_score F (j-p.H*n) n
  rw [sub_add_cancel,v] at q
  exact add_right_cancel q.symm

theorem common_high (hs : 0 < s) (ht : 0 < t) (x z : ℤ) :
    ∃ n : ℕ, z < x+p.P*↑(s*(t*n):ℕ) := by
  let k := (z-x+1).toNat
  have first : k ≤ t*k := Nat.le_mul_of_pos_left _ ht
  have second : t*k ≤ s*(t*k) := Nat.le_mul_of_pos_left _ hs
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ p.P by have := p.pos; omega)
    (Int.natCast_nonneg (s*(t*k)))
  refine ⟨k,?_⟩
  unfold k at *
  omega

theorem line_aux (f : Rule F) (g : Rule G) (h : Run F G a)
    (fs : F.slope=s) (gt : G.slope=t) : Line F G b := by
  refine ⟨p.inc h.inc,p.excludes_score f fs (h.avoids f.wide),
    p.excludes_score g gt (h.swap.avoids g.wide),?_⟩
  intro x no
  let M := max (F.value a p.u) (G.value a p.u)
  have := f.large
  have := g.large
  obtain ⟨n,big⟩ := p.common_high (show 0 < s by omega) (show 0 < t by omega)
    x (max (a p.u) M)
  let y := x+p.P*↑(s*(t*n):ℕ)
  have hi : a p.u < y := (le_max_left ..).trans_lt big
  have late : M < y := (le_max_right ..).trans_lt big
  rcases h.cover f g ((h.pos _).trans hi) (p.miss h.inc no _ hi) with u|u
  · have bound : F.value a p.u < y := (le_max_left ..).trans_lt late
    have eq : y=x+F.slope*(p.P*↑(t*n:ℕ)) := by unfold y; rw [fs]; push_cast; ring
    change Output _ _ y at u
    rw [eq] at bound u
    exact Or.inl (p.pull_score f h.inc _ bound u)
  have bound : G.value a p.u < y := (le_max_right ..).trans_lt late
  have eq : y=x+G.slope*(p.P*↑(s*n:ℕ)) := by unfold y; rw [gt]; push_cast; ring
  change Output _ _ y at u
  rw [eq] at bound u
  exact Or.inr (p.pull_score g h.inc _ bound u)

theorem line (f : Rule F) (g : Rule G) (h : Run F G a) : Line F G b :=
  p.line_aux (s := F.slope.toNat) (t := G.slope.toNat) f g h
    (by have := f.large; omega) (by have := g.large; omega)

end Greedy.Successive.Lift
