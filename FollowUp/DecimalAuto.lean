module

public import FollowUp.DecimalRules
public import Mathlib.Data.Nat.ModEq
public import Conjectures.Traps.Tails

/-!
# Decimal automaticity and failure of eventual periodicity

In addition to the current and following membership bits, it suffices
to remember zero and the residue modulo 10m. The converse obstruction
to periodicity is a descent on a proposed period, using just the final
digits 4 and 7.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Decimal
open Several

variable {m : ℕ} {a : ℕ → ℤ}

theorem extra_mod (p : 0 < m) (n : ℕ) :
    Extra m (n:ℤ) ↔ n%(10*m) = 3 := by
  constructor
  · rintro ⟨y,hy,e⟩
    have E : n = 3+10*m*y.toNat := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg hy,e]
      ring
    rw [E,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 3 < 10*m)]
  intro he
  have eq := Nat.mod_add_div n (10*m)
  rw [he] at eq
  refine ⟨↑(n/(10*m)),Int.natCast_nonneg _,?_⟩
  have eq' := congrArg (fun z : ℕ => (z:ℤ)) eq
  push_cast at eq' ⊢
  linarith

abbrev Memory (m : ℕ) := Fin (10*m) × Prop × Prop × Prop

def key (p : 0 < m) (a : ℕ → ℤ) (n : ℕ) : Memory m :=
  (⟨n%(10*m),Nat.mod_lt _ (by omega)⟩,n=0,Occurs a n,Occurs a ((n:ℤ)+1))

theorem key_eq (p : 0 < m) {u v : ℕ} :
    key p a u = key p a v ↔ u%(10*m) = v%(10*m) ∧ (u=0 ↔ v=0) ∧
      (Occurs a u ↔ Occurs a v) ∧ (Occurs a ((u:ℤ)+1) ↔ Occurs a ((v:ℤ)+1)) := by
  simp only [key,Prod.mk.injEq,Fin.mk.injEq,eq_iff_iff]

theorem digit (hm : m%10 = 3) (h : Process m a) {p : 0 < m} {u v : ℕ}
    (eq : key p a u = key p a v) {d : ℤ} (lo : 0 ≤ d) (hi : d ≤ 10) :
    Occurs a (10*(u:ℤ)+d) ↔ Occurs a (10*(v:ℤ)+d) := by
  obtain ⟨res,z,now,next⟩ := (key_eq p).mp eq
  by_cases f : d = 4
  · subst d
    apply not_iff_not.mp
    rw [miss4 hm h (Int.natCast_nonneg u),miss4 hm h (Int.natCast_nonneg v),now]
    exact and_congr (by omega) Iff.rfl
  by_cases s : d = 7
  · subst d
    apply not_iff_not.mp
    rw [miss7 hm h (Int.natCast_nonneg u),miss7 hm h (Int.natCast_nonneg v),
      extra_mod p,extra_mod p,res,Duo,Duo,now,next]
  by_cases un : u = 0
  · rw [un,z.mp un]
  by_cases d0 : d = 0
  · subst d
    exact iff_of_true (hit p h (by omega) (by unfold End; omega))
      (hit p h (by omega) (by unfold End; omega))
  exact iff_of_true (hit p h (by omega) (by unfold End; omega))
    (hit p h (by omega) (by unfold End; omega))

theorem automatic (hm : m%10 = 3) (h : Process m a) :
    Automatic 10 (fun n => Occurs a n) := by
  have p : 0 < m := by omega
  apply automatic_of_key (by decide) (key p a)
  · exact fun _ _ eq => ((key_eq p).mp eq).2.2.1
  intro u v eq r
  obtain ⟨res,z,_⟩ := (key_eq p).mp eq
  have lt := r.isLt
  have e : u ≡ v [MOD 10*m] := res
  rw [key_eq]
  refine ⟨(e.mul_left 10).add_right r.val,by omega,?_,?_⟩
  · push_cast
    exact digit hm h eq (by omega) (by omega)
  push_cast
  rw [add_assoc,add_assoc (10*(v:ℤ))]
  exact digit hm h eq (by omega) (by omega)

theorem first_stream (hm : m%10 = 3) (h : Process m a) (k : ℕ) :
    Output F a (100*(k:ℤ)+17) ∧ ¬ Output (G m) a (100*(k:ℤ)+17) := by
  have p : 0 < m := by omega
  constructor
  · have d := duo p h (x := 10*k+1) (by omega) (by unfold End; omega)
      (by unfold End; omega)
    rw [show 100*(k:ℤ)+17 = 10*(10*k+1)+7 by ring]
    exact out7 h d
  rintro ⟨j,e⟩
  rw [valG p] at e
  have := gap p h j
  have := h.inc (show j < j+1 by omega)
  rcases (show a (j+1)-a j = 1 ∨ a (j+1)-a j = 2 by omega) with l|l <;>
    rw [l] at e <;> omega

theorem not_periodic (hm : m%10 = 3) (h : Process m a) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  classical
  rintro ⟨t,p,hp,per⟩
  let candidate (b : ℕ) := 0 < b ∧ ∀ y : ℕ, t ≤ y → (Occurs a y ↔ Occurs a (y+b:ℕ))
  have ex : ∃ b, candidate b := ⟨p,hp,per⟩
  let b := Nat.find ex
  have good : candidate b := Nat.find_spec ex
  obtain ⟨hb,shift⟩ := good
  have pos : 0 < m := by omega
  let x := 100*t+17
  have tx : t ≤ x := by unfold x; omega
  have miss : ¬ Occurs a x := by
    unfold x
    push_cast
    exact h.omit forwardF (first_stream hm h t).1
  have no1 := mt (shift x tx).mpr miss
  have no2 := mt (shift (x+b) (by omega)).mpr no1
  have end1 := ends pos h (by unfold x; omega) no1
  have end2 := ends pos h (by unfold x; omega) no2
  unfold End x at end1 end2
  have div : b = 10*(b/10) := by omega
  apply Nat.find_min ex (m := b/10) (show b/10 < b by omega)
  refine ⟨by omega,?_⟩
  intro y hy
  by_cases yz : y = 0
  · have e := shift 0 (by omega)
    have forced_zero : ¬ Occurs a (0:ℕ) := by
      rintro ⟨j,ej⟩
      have := h.pos j
      omega
    have no := mt e.mpr forced_zero
    have last := ends pos h (by omega) no
    unfold End at last
    omega
  have eq := shift (10*y+4) (by omega)
  rw [show 10*y+4+b = 10*(y+b/10)+4 by omega] at eq
  push_cast at eq
  have neg := not_congr eq
  rw [miss4 hm h (by omega),miss4 hm h (by omega),
    and_iff_right (by omega : 0 < (y:ℤ)),and_iff_right (by omega)] at neg
  exact not_iff_not.mp (by push_cast; exact neg)

end Greedy.Decimal
