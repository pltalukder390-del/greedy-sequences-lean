module

public import FollowUp.EdgeShort
public import FollowUp.EdgeFinite

/-!
# Both edge predictions in Observation 3.13 for arbitrary positive parameters
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

open Below

variable {σ : Type} {a : ℕ → ℤ} {u v d : ℕ}

theorem long_right (h : Law u 1 d a) (l : u+1≤d) [Fintype σ]
    {D : DFA (Fin (u+1)) σ} (w : Reads D a) : 5≤Fintype.card σ := by
  have := h.left
  by_cases e : u=1
  · subst u
    obtain ⟨F,q⟩ := observe (s:=2) (by omega) (by norm_num) w
    have := Binary.binary h l q
    omega
  let p := params h l
  have z : (↑(u+1:ℕ):ℤ)=p.s := Nat.cast_add u 1
  obtain ⟨F,q⟩ := observe p.base z w
  exact (data h l).five q (by change 3≤p.s; omega) (by change ((1:ℕ):ℤ)=1; simp)

theorem long_left (h : Law 1 v d a) (l : 1+v≤d) [Fintype σ]
    {D : DFA (Fin (1+v)) σ} (w : Reads D a) : 6≤Fintype.card σ := by
  have := h.right
  by_cases e : v=1
  · subst v
    obtain ⟨F,q⟩ := observe (s:=2) (by omega) (by norm_num) w
    exact Binary.binary h l q
  let p := params h l
  have z : (↑(1+v:ℕ):ℤ)=p.s := Nat.cast_add 1 v
  obtain ⟨F,q⟩ := observe p.base z w
  exact (data h l).six q (by change 3≤p.s; omega) (by change (v:ℤ)=p.s-1; omega)

theorem adjacent (h : Law u v 1 a) :
    Minimal a (u+v) (if u=v then 3 else 4) := by
  rw [←unit_size h.left h.right]
  exact (exact_size h (by have := h.left; have := h.right; omega)).1

theorem right_iff (h : Law u 1 d a) : Minimal a (u+1) 4 ↔ max d 2≤u := by
  have pd := h.lag
  have pu := h.left
  constructor
  · intro w
    by_cases e : u+1≤d
    · obtain ⟨T,_,D,t,g⟩ := w.1
      have := long_right h e g
      omega
    by_cases l : u=1
    · subst u
      have m := unique_size (exact_size h (by omega)).1 w
      have f := (three_iff (d:=d) pu (by omega : 0<1)).mpr ⟨by omega,rfl⟩
      omega
    omega
  · intro t
    rw [←right_size (by omega : 2≤u) pd (by omega)]
    exact (exact_size h (by omega)).1

theorem left_iff (h : Law 1 v d a) (hd : 2≤d) : Minimal a (1+v) 5 ↔ d+1≤v := by
  constructor
  · intro w
    by_cases e : 1+v≤d
    · obtain ⟨T,_,D,t,g⟩ := w.1
      have := long_left h e g
      omega
    have f := unique_size (exact_size h (by omega)).1 w
    rw [left_size hd (by omega)] at f
    split_ifs at f <;> omega
  · intro t
    have f := (exact_size h (by omega)).1
    rw [left_size hd (by omega),ite_eq_left (show d<v by omega)] at f
    exact f

theorem observation :
    (∀ u v : ℕ, 0<u → ∀ hv : 0<v, ∀ a, (form u v 1 hv).Run a →
      Minimal a (u+v) (if u=v then 3 else 4)) ∧
    (∀ u d : ℕ, 0<u → 0<d → ∀ a, (form u 1 d (by decide)).Run a →
      (Minimal a (u+1) 4 ↔ max d 2≤u)) ∧
    (∀ v d : ℕ, ∀ hv : 0<v, 2≤d → ∀ a, (form 1 v d hv).Run a →
      (Minimal a (1+v) 5 ↔ d+1≤v)) :=
  ⟨fun _ _ hu hv _ g => adjacent (rule hu hv (by decide) g),
    fun _ _ hu hd _ g => right_iff (rule hu (by decide) hd g),
    fun _ _ hv hd _ g => left_iff (rule (by decide) hv (by omega) g) hd⟩

end Greedy.Lag.Edge
