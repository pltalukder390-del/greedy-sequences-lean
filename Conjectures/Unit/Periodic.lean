module

public import Conjectures.Greedy.Automatic

/-!
# Eventual periodicity from bounded gaps at slope one

For the finite memory argument it suffices to store the positions of
H+1 consecutive terms relative to the first. Earlier windows cannot
produce a future obstruction; a legal trial transported from another
state cannot look back beyond this memory either.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy

def PeriodicGaps (a : ℕ → ℤ) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ i ≥ N, a (i+p+1)-a (i+p) = a (i+1)-a i

namespace Form

variable {F : Form} {a : ℕ → ℤ} {G : ℤ}

def margin (F : Form) (G : ℤ) : ℕ := (F.cost * ((F.d : ℤ)*G)).toNat

def memory (F : Form) (G : ℤ) : ℕ := F.margin G + F.d

def Matches (a : ℕ → ℤ) (H n m : ℕ) : Prop :=
  ∀ i ≤ H, a (m+i) = a (n+i)+(a m-a n)

theorem Matches.symm {H n m : ℕ} (h : Matches a H n m) : Matches a H m n := by
  intro i hi
  have := h i hi
  omega

theorem growth_from (ha : StrictMono a) (n i : ℕ) :
    a n + (i : ℤ) ≤ a (n+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := ha (show n+i < n+(i+1) by omega)
    omega

theorem unit_error (h : F.Run a) (hs : F.slope = 1)
    (gaps : ∀ i, a (i+1)-a i ≤ G) (i : ℕ) :
    |F.value a i-a i| ≤ (F.margin G : ℤ) := by
  have hw := rise (p := a) (x := i) (B := G) F.d (fun j _ _ => gaps j)
  have ht := (value_error (F := F) h.inc i).trans (mul_le_mul_of_nonneg_left hw F.cost_nonneg)
  rw [hs,one_mul] at ht
  unfold margin
  omega

theorem shift_trial (hs : F.slope = 1) {i j : ℕ} {δ : ℤ}
    (he : ∀ r < F.d, a (j+r) = a (i+r)+δ) (x : ℤ) :
    F.trial a j (x+δ) = F.trial a i x + δ := by
  have ht : (∑ r ∈ range F.d, F.c r * a (j+r)) =
      ∑ r ∈ range F.d, F.c r * (a (i+r)+δ) :=
    sum_congr rfl (fun r hr => by rw [he r (mem_range.mp hr)])
  unfold slope at hs
  rw [trial,trial,ht]
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  linarith [congrArg (· * δ) hs]

/-- If two memories agree, the trial accepted after the first can be
translated to a legal candidate after the second. -/
theorem match_le (h : F.Run a) (hs : F.slope = 1)
    (gaps : ∀ i, a (i+1)-a i ≤ G) {n m : ℕ} (hm : Matches a (F.memory G) n m) :
    a (m+F.memory G+1) ≤ a (n+F.memory G+1) + (a m-a n) := by
  let b := F.margin G
  let H := F.memory G
  let δ := a m-a n
  let x := a (n+H+1)
  let i := n+b+1
  let j := m+b+1
  have he : H = b+F.d := rfl
  have hi : i+F.d = n+H+1 := by unfold i; omega
  have hj : j+F.d = m+H+1 := by unfold j; omega
  have lo : a (m+H) < x+δ := by
    have he' := hm H le_rfl
    have := h.inc (show n+H < n+H+1 by omega)
    unfold x δ
    omega
  have ht : F.trial a j (x+δ) = F.value a i+δ := by
    rw [value,hi]
    apply shift_trial hs
    intro r hr
    simpa only [i,j,δ,Nat.add_assoc] using hm (b+1+r) (by change b+1+r ≤ H; omega)
  have hv : a m < F.value a i+δ := by
    have := (abs_le.mp (unit_error h hs gaps i)).1
    have hg := growth_from h.inc n (b+1)
    rw [← Nat.add_assoc] at hg
    change - (b : ℤ) ≤ F.value a i - a i at this
    unfold i δ at *
    omega
  have legal : F.Legal a j (x+δ) := by
    refine ⟨?_,?_,?_⟩
    · intro t hlt
      by_cases hp : t < m
      · have hd : F.value a t-a t ≤ (b : ℤ) := (abs_le.mp (unit_error h hs gaps t)).2
        have hx := h.inc hp
        have hg := growth_from h.inc m H
        omega
      obtain ⟨v,rfl⟩ : ∃ v, t = m+v := ⟨t-m,by omega⟩
      have hb : v ≤ b := by unfold j at hlt; omega
      have hy : F.value a (m+v) = F.value a (n+v)+δ := by
        rw [value,value,Nat.add_assoc m,Nat.add_assoc n,hm (v+F.d) (by change v+F.d ≤ H; omega)]
        apply shift_trial hs
        intro r hr
        simpa only [δ,Nat.add_assoc] using hm (v+r) (by change v+r ≤ H; omega)
      have hn := h.avoids (n+v) (n+H+1)
      unfold x
      omega
    · rw [ht]
      have hn := h.avoids i (n+H+1)
      unfold x
      omega
    · intro t hlt
      rw [ht]
      by_cases hp : t < m
      · have := h.inc hp
        omega
      obtain ⟨v,rfl⟩ : ∃ v, t = m+v := ⟨t-m,by omega⟩
      have ht' : a (m+v) = a (n+v)+δ := hm v (by change v ≤ H; omega)
      have := h.avoids i (n+v)
      omega
  have last := h.least j (x+δ) (by simpa [hj] using lo) legal
  rw [hj] at last
  exact last

theorem match_next (h : F.Run a) (hs : F.slope = 1)
    (gaps : ∀ i, a (i+1)-a i ≤ G) {n m : ℕ} (hm : Matches a (F.memory G) n m) :
    Matches a (F.memory G+1) n m := by
  intro i hi
  by_cases he : i ≤ F.memory G
  · exact hm i he
  have h1 := match_le h hs gaps hm
  have h2 := match_le h hs gaps hm.symm
  rw [show i = F.memory G+1 by omega,← Nat.add_assoc,← Nat.add_assoc]
  omega

theorem match_tail (h : F.Run a) (hs : F.slope = 1)
    (gaps : ∀ i, a (i+1)-a i ≤ G) {n m : ℕ} (hm : Matches a (F.memory G) n m)
    (t : ℕ) : a (m+t+1)-a (m+t) = a (n+t+1)-a (n+t) := by
  have he (u : ℕ) : Matches a (F.memory G) (n+u) (m+u) := by
    induction u with
    | zero => exact hm
    | succ u ih =>
      have ht := match_next h hs gaps ih
      intro i hi
      have h₁ := ht (1+i) (by omega)
      have h₂ := ht 1 (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc] at h₁
      rw [← Nat.add_assoc m u,← Nat.add_assoc n u]
      omega
  have hl := match_next h hs gaps (he t) 1 (by omega)
  omega

theorem eventually_periodic_of_bounded (h : F.Run a) (hs : F.slope = 1)
    (gaps : ∀ i, a (i+1)-a i ≤ G) : PeriodicGaps a := by
  let H := F.memory G
  let key (n : ℕ) : Fin (H+1) → ↥(Icc (0:ℤ) ((H : ℤ)*G)) := fun i =>
    ⟨a (n+i.val) - a n, mem_Icc.mpr (by
      have hx := h.inc.monotone (show n ≤ n+i.val by omega)
      have hy := h.inc.monotone (show n+i.val ≤ n+H by omega)
      have := rise (p := a) (x := n) (B := G) H (fun j _ _ => gaps j)
      omega)⟩
  obtain ⟨n,m,hnm,he⟩ := Finite.exists_ne_map_eq_of_infinite key
  have hm : Matches a (F.memory G) n m := by
    intro i hi
    have hz : a (n+i)-a n = a (m+i)-a m :=
      congrArg Subtype.val (congrFun he ⟨i,by change i < F.memory G+1; omega⟩)
    omega
  have per {u v : ℕ} (huv : u < v) (hu : Matches a (F.memory G) u v) :
      PeriodicGaps a := by
    refine ⟨u,v-u,by omega,fun i hi => ?_⟩
    have ht := match_tail h hs gaps hu (i-u)
    rwa [show v+(i-u) = i+(v-u) by omega, show u+(i-u) = i by omega] at ht
  exact (lt_or_gt_of_ne hnm).elim (fun hl => per hl hm) (fun hl => per hl hm.symm)

end Form
end Greedy
