module

public import FollowUp.ScaleReduction

/-!
# When the remaining modulus lacks the odd multiplier

An inverse modulo P^(N+1), where P is the numerator of p/C in lowest
terms, selects one offset. No smaller offset can meet the required
divisibility condition. The same prefix therefore distinguishes it
from all the earlier offsets.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales
open Several

variable {p q C g P c : ℕ} {a : ℕ → ℤ}

def oddBound (p q N : ℕ) :=
  2*4^N*(p^(N+1)*(1+8*q)+16*q*p^(N+1)*N)

def oddOffset (p q g t N i : ℕ) :=
  (4*p)^t*(2*4^N*(p^(N+1)*(1+8*q)+16*q*g^(N+1)*i))

def inner (p q P g t N y : ℕ) :=
  p^t*g^(N+1)*(P^(N+1)*(1+8*q)+16*q*y)

theorem offset_expand (ep : p=g*P) (eC : C=g*c) (t N i v : ℕ) :
    (4*p)^t*C*(2*4^N*16*q*g^N*v)+oddOffset p q g t N i =
      2*4^(t+N)*inner p q P g t N (c*v+i) := by
  unfold oddOffset inner
  rw [ep,eC]
  simp only [mul_pow,pow_add,pow_one]
  ring

theorem Pair.align_hole (h : Pair p q a) (ep : p=g*P) {w t N y u : ℕ}
    (ow : Odd w) (e : y=P^(N+1)*u) : Hole a (2*4^(t+N)*inner p w P g t N y) := by
  rw [show 2*4^(t+N)*inner p w P g t N y =
      2*4^(t+N)*p^(t+N+1)*(1+8*(w*(1+2*u))) by
    unfold inner
    rw [ep,e]
    simp only [mul_pow,pow_add,pow_one]
    ring]
  exact h.sufficient _ (ow.mul (odd_step u))

theorem drop_constant {D w N y : ℕ} (dp : D ∣ P) (od : Odd D) (co : D.Coprime w)
    (e : D^(N+1) ∣ P^(N+1)*(1+8*w)+16*w*y) : D^(N+1) ∣ y := by
  have z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd dp _) _)).mpr e
  exact (((coprime16 od).mul_right co).pow_left _).dvd_of_dvd_mul_left z

/-- The step w and the modulus D depend only on the two reduced ratios.
The case of a common divisor uses w=1. -/
theorem Pair.force_divisor (h : Pair p q a) (ep : p=g*P) (hp : 1 < P)
    (nd : ¬ q ∣ p) : ∃ w D, Odd w ∧ w ≤ q ∧ 1 < D ∧ D ∣ P ∧
      ∀ t N y, Hole a (2*4^(t+N)*inner p w P g t N y) → D^(N+1) ∣ y := by
  obtain ⟨d,Q,R,_,hq,eq,er,cop⟩ := reduce_ratio h.right.pos nd
  have op := h.left.of_dvd_nat (show P ∣ p from ⟨g,by rw [ep,mul_comm]⟩)
  have dq : Q ∣ q := ⟨d,by rw [eq,mul_comm]⟩
  by_cases c : P.Coprime Q
  · refine ⟨Q,P,h.right.of_dvd_nat dq,Nat.le_of_dvd h.right.pos dq,hp,dvd_refl _,?_⟩
    intro t N y m
    apply drop_constant (dvd_refl P) op c
    rcases h.transfer er eq ep t N _ m with u|u
    · exact u
    have v := (cop.pow_right _).dvd_of_dvd_mul_left (dvd_trans (dvd_mul_right Q _) u)
    have w := (Nat.dvd_add_iff_left (show Q ∣ 16*Q*y from ⟨16*y,by ring⟩)).mpr v
    apply False.elim
    apply no_other hq (c.symm.pow_right (N+1)) 1
    simpa using w
  let D := P.gcd Q
  have large := gcd_large (by omega) c
  have dp : D ∣ P := Nat.gcd_dvd_left _ _
  have co : D.Coprime R := cop.of_dvd_left (Nat.gcd_dvd_right _ _)
  refine ⟨1,D,by decide,h.right.pos,large,dp,?_⟩
  intro t N y m
  apply drop_constant dp (op.of_dvd_nat dp) (Nat.coprime_one_right _)
  rcases h.transfer er eq ep t N _ m with u|u
  · exact dvd_trans (pow_dvd_pow_of_dvd dp _) u
  exact ((co.pow_left _).pow_right _).dvd_of_dvd_mul_left
    (dvd_trans (pow_dvd_pow_of_dvd dp _) (dvd_trans (dvd_mul_left _ Q) u))

theorem Pair.odd_separation (h : Pair p q a) (other : ¬ q ∣ p)
    (t N : ℕ) (room : oddBound p q N < C) (nd : ¬ p ∣ C) :
    Separated (fun x => Occurs a x) ((4*p)^t*C) N := by
  obtain ⟨g,P,c,pg,hp,ep,eC,cop⟩ := reduce_ratio h.left.pos nd
  obtain ⟨w,D,ow,small,large,dp,force⟩ := h.force_divisor ep hp other
  have pp := h.left.pos
  refine ⟨oddOffset p w g t N,?_,?_⟩
  · intro i hi
    have gp : g ≤ p := Nat.le_of_dvd pp ⟨P,ep⟩
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _))
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ small)
        (Nat.pow_le_pow_left gp _)) hi.le))) room
  intro i j ji hi
  obtain ⟨v,u,e⟩ := align (cop.pow_left (N+1)) i (r := 0) (by positivity)
  rw [zero_add] at e
  refine ⟨2*4^N*16*w*g^N*v,?_⟩
  rw [offset_expand ep eC,offset_expand ep eC]
  intro same
  apply (h.align_hole (t := t) ep ow e).2
  apply same.mpr
  by_contra no
  have m : Hole a (2*4^(t+N)*inner p w P g t N (c*v+j)) :=
    ⟨by unfold inner; positivity,no⟩
  have di := dvd_trans (pow_dvd_pow_of_dvd dp (N+1))
    (show P^(N+1) ∣ c*v+i from ⟨u,e⟩)
  exact apart large ji hi di (force t N (c*v+j) m)

end Greedy.TwoScales
