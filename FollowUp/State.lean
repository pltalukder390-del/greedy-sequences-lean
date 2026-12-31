module

public import FollowUp.DecimalAuto
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-!
# A decimal machine with 3m+1 states

For a positive prefix n we need n modulo m, together with one of
three cases: n is absent, n is present and 10n+7 is absent, or both
are present. Zero gets a separate state.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Decimal

open Several
variable {m : ℕ} {a : ℕ → ℤ} {u v : ℕ}

abbrev State (m : ℕ) := Option (Fin m × Fin 3)

theorem card_state (m : ℕ) : Fintype.card (State m) = 3*m+1 := by
  simp [State,Fintype.card_prod,Nat.mul_comm]

def Closed (a : ℕ → ℤ) (m : ℕ) (n : ℕ) := Duo a n ∨ Extra m n

noncomputable def tag (a : ℕ → ℤ) (m n : ℕ) : Fin 3 := by
  classical
  exact if Occurs a n then if Closed a m n then 1 else 2 else 0

noncomputable def state (p : 0 < m) (a : ℕ → ℤ) (n : ℕ) : State m :=
  if n = 0 then none else some (⟨n%m,Nat.mod_lt _ p⟩,tag a m n)

theorem closed_selected (hm : m%10 = 3) (h : Process m a) (n : ℕ)
    (c : Closed a m n) : Occurs a n := by
  rcases c with d|⟨y,hy,e⟩
  · exact d.1
  have pos : 0 ≤ (m:ℤ)*y := by positivity
  exact hit (by omega) h (by omega) (by unfold End; omega)

theorem equal_tag (hm : m%10 = 3) (h : Process m a) :
    tag a m u = tag a m v ↔
      (Occurs a u ↔ Occurs a v) ∧ (Closed a m u ↔ Closed a m v) := by
  have ul := closed_selected hm h u
  have vl := closed_selected hm h v
  by_cases hu : Occurs a u <;> by_cases hv : Occurs a v <;>
    by_cases cu : Closed a m u <;> by_cases cv : Closed a m v <;>
    simp_all [tag]

theorem equal_state (hm : m%10 = 3) (h : Process m a) (p : 0 < m) :
    state p a u = state p a v ↔
    (u = 0 ↔ v = 0) ∧ u%m = v%m ∧
    (Occurs a u ↔ Occurs a v) ∧ (Closed a m u ↔ Closed a m v) := by
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [state,hu,hv,equal_tag hm h]

theorem small_digit (hm : m%10 = 3) (h : Process m a) {p : 0 < m}
    (eq : state p a u = state p a v) {d : ℤ} (lo : 0 ≤ d) (hi : d ≤ 10) :
    Occurs a (10*(u:ℤ)+d) ↔ Occurs a (10*(v:ℤ)+d) := by
  obtain ⟨z,_,now,block⟩ := (equal_state hm h p).mp eq
  by_cases f : d = 4
  · subst d
    apply not_iff_not.mp
    rw [miss4 hm h (Int.natCast_nonneg u),miss4 hm h (Int.natCast_nonneg v),now]
    exact and_congr (by omega) Iff.rfl
  by_cases s : d = 7
  · subst d
    apply not_iff_not.mp
    rw [miss7 hm h (Int.natCast_nonneg u),miss7 hm h (Int.natCast_nonneg v)]
    exact block
  by_cases un : u = 0
  · rw [un,z.mp un]
  exact iff_of_true (hit p h (by omega) (by unfold End; omega))
    (hit p h (by omega) (by unfold End; omega))

theorem state_step (hm : m%10 = 3) (h : Process m a) (p : 0 < m)
    (eq : state p a u = state p a v) (r : Fin 10) :
    state p a (10*u+r.val) = state p a (10*v+r.val) := by
  obtain ⟨z,res,_⟩ := (equal_state hm h p).mp eq
  have lt := r.isLt
  have e : u ≡ v [MOD m] := res
  have now : Occurs a ↑(10*u+r.val) ↔ Occurs a ↑(10*v+r.val) := by
    push_cast
    exact small_digit hm h eq (by omega) (by omega)
  have next : Occurs a (↑(10*u+r.val)+1) ↔ Occurs a (↑(10*v+r.val)+1) := by
    push_cast
    rw [add_assoc,add_assoc (10*(v:ℤ))]
    exact small_digit hm h eq (by omega) (by omega)
  rw [equal_state hm h p]
  refine ⟨by omega,(e.mul_left 10).add_right r.val,now,?_⟩
  have large : (10*u+r.val)%(10*m) = (10*v+r.val)%(10*m) :=
    (e.mul_left' 10).add_right r.val
  unfold Closed Duo
  rw [now,next,extra_mod p,extra_mod p,large]

def Reads {σ : Type} (M : DFA (Fin 10) σ) (a : ℕ → ℤ) :=
  ∀ ds, ds ∈ M.accepts ↔ Occurs a (readDigits ds)

theorem upper (hm : m%10 = 3) (h : Process m a) :
    ∃ M : DFA (Fin 10) (State m), Reads M a := by
  have p : 0 < m := by omega
  obtain ⟨rep,M,hr,he,ha⟩ := machine_of_key (b := 10) (state p a)
    (fun n => Occurs a n) (fun _ _ e => state_step hm h p e)
  refine ⟨M,fun ds => ?_⟩
  rw [DFA.mem_accepts,he,ha]
  exact ((equal_state hm h p).mp (hr _)).2.2.1

end Greedy.Decimal
