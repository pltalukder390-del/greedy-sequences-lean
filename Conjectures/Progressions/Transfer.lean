module

public import Conjectures.Progressions.Sharp
public import Conjectures.Progressions.Prefix
public import Mathlib.Data.Fintype.Pi

/-!
# Index windows for equally spaced sums

sigma(n) = n - s eta(n) is a bounded integer in the index coordinate.
A bounded window of sigma around p determines the windows around
s*p + r. This concerns the term index, not membership in the value set.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.AP.Shape

def left (P : Shape) : ℕ := (P.cap / ((P.s : ℤ)-1)).toNat+1

def size (P : Shape) : ℕ := P.left + P.w + 1

abbrev Window (P : Shape) := Vector (Fin (P.cap.toNat+1)) P.size

abbrev State (P : Shape) := Fin (P.left+1) × P.Window

variable {P : Shape} {a : ℕ → ℤ}

theorem state_finite (P : Shape) : Finite P.State := by
  let f : P.State → Fin (P.left+1) × (Fin P.size → Fin (P.cap.toNat+1)) :=
    fun x => (x.1, fun i => x.2[i.val])
  apply Finite.of_injective f
  intro x y he
  simp only [f, Prod.mk.injEq] at he
  exact Prod.ext he.1 (Vector.ext fun i hi => congrFun he.2 ⟨i,hi⟩)

theorem left_spec (P : Shape) : P.cap < (P.left : ℤ)*((P.s : ℤ)-1) := by
  apply (Int.ediv_lt_iff_lt_mul (by have := P.hs; omega : 0 < (P.s : ℤ)-1)).mp
  unfold left
  omega

theorem rank_sigma (h : P.form.Run a) (i : ℕ) :
    (P.s : ℤ) * P.rank a i + (∑ j ∈ range P.s, P.sigma a (i+j*P.d)) =
      (P.s : ℤ)^2*i + ((P.s : ℤ)*(P.s-1 : ℤ) + ((P.s : ℤ)+1)*P.moment) := by
  rw [rank_formula h]
  simp only [sigma, Nat.cast_add, Nat.cast_mul, sum_sub_distrib, sum_add_distrib,
    sum_const, card_range, Int.nsmul_eq_mul, ← mul_sum]
  unfold base moment
  ring

/-- Store the entries in a strict vector, so reading a digit never recomputes
a previous window. Truncation affects only malformed unreachable inputs. -/
def pack (P : Shape) (f : ℤ → ℤ) : P.Window :=
  Vector.ofFn fun i => ⟨min (f ((i.val : ℤ)-P.left)).toNat P.cap.toNat, by omega⟩

def sample (P : Shape) (v : P.Window) (z : ℤ) : ℤ :=
  if h : (z+P.left).toNat < P.size then v[(z+P.left).toNat].val else 0

def state (P : Shape) (a : ℕ → ℤ) (p : ℕ) : P.State :=
  (⟨min p P.left, by omega⟩, P.pack (fun z => P.sigma a ((p : ℤ)+z).toNat))

theorem state_sample (h : P.form.Run a) (p : ℕ) {z : ℤ}
    (hz : -(P.left : ℤ) ≤ z ∧ z ≤ P.w) :
    P.sample (P.state a p).2 z = P.sigma a ((p : ℤ)+z).toNat := by
  have hi : (z+P.left).toNat < P.size := by unfold size; omega
  simp only [sample,state,pack,dite_eq_left hi,Vector.getElem_ofFn]
  rw [show (↑(z + P.left).toNat : ℤ) - P.left = z by omega]
  have := sharp_sigma h ((p : ℤ)+z).toNat
  omega

/-- The first threshold strictly above the child input has relative
index in (-left,d]. Its predecessor is also accessible in the parent. -/
theorem offset_bounds (h : P.form.Run a) {x p : ℕ} {u : ℤ}
    (hu : -(P.left : ℤ) ≤ u ∧ u < (P.w : ℤ)+P.s)
    (hx : (x : ℤ) = (P.s : ℤ)*p+u) :
    -(P.left : ℤ) < (eta a x : ℤ)-p ∧ (eta a x : ℤ)-p ≤ P.d := by
  have hs : 0 < (P.s : ℤ) := by have := P.hs; omega
  have he : (P.s : ℤ)*((eta a x : ℤ)-p) = u-P.sigma a x := by
    unfold sigma; rw [hx]; ring
  obtain ⟨hl,hr⟩ := sharp_sigma h x
  constructor
  · apply lt_of_mul_lt_mul_left _ hs.le
    linarith [P.left_spec]
  · have hw : (P.w : ℤ) = (P.s : ℤ)*P.d := Nat.cast_mul _ _
    suffices hh : (eta a x : ℤ)-p < (P.d : ℤ)+1 by omega
    apply lt_of_mul_lt_mul_left _ hs.le
    linarith

/-- Scaled relative threshold s * (rho(p+j) - s*p), computed in the parent. -/
def threshold (P : Shape) (v : P.Window) (j : ℤ) : ℤ :=
  (P.s : ℤ)^2*j + (P.s : ℤ)*(P.s-1 : ℤ) + ((P.s : ℤ)+1)*P.moment -
    ∑ i ∈ range P.s, P.sample v (j+↑(i*P.d))

theorem threshold_eq (h : P.form.Run a) {p : ℕ} (hp : P.left ≤ p) {j : ℤ}
    (hj : -(P.left : ℤ) ≤ j ∧ j ≤ P.d) :
    P.threshold (P.state a p).2 j =
      (P.s : ℤ)*(P.rank a ((p : ℤ)+j).toNat - (P.s : ℤ)*p) := by
  let k := ((p : ℤ)+j).toNat
  have hk : (k : ℤ) = p+j := by unfold k; omega
  have he : (∑ i ∈ range P.s, P.sample (P.state a p).2 (j+↑(i*P.d))) =
      ∑ i ∈ range P.s, P.sigma a (k+i*P.d) := by
    apply sum_congr rfl
    intro i hi
    have h1 : i*P.d ≤ P.width :=
      Nat.mul_le_mul_right _ (show i ≤ P.s-1 by have := mem_range.mp hi; omega)
    have h2 : P.width + P.d = P.w := P.width_add
    rw [state_sample h p (by omega)]
    congr 1
    omega
  have hr := rank_sigma h k
  rw [hk] at hr
  rw [threshold,he]
  change _ = (P.s : ℤ)*(P.rank a k - (P.s : ℤ)*p)
  linarith

def offset (P : Shape) (v : P.Window) (u : ℤ) : ℤ :=
  (↑(((Icc (-(P.left : ℤ)) (P.d : ℤ)).filter
    (fun j => P.threshold v j ≤ (P.s : ℤ)*u)).card) : ℤ) - P.left

theorem offset_eq (h : P.form.Run a) {x p : ℕ} {u : ℤ}
    (hp : P.left ≤ p) (hu : -(P.left : ℤ) ≤ u ∧ u < (P.w : ℤ)+P.s)
    (hx : (x : ℤ) = (P.s : ℤ)*p+u) :
    P.offset (P.state a p).2 u = (eta a x : ℤ)-p := by
  have hs : 0 < (P.s : ℤ) := by have := P.hs; omega
  have hv := offset_bounds h hu hx
  have he : (Icc (-(P.left : ℤ)) (P.d : ℤ)).filter
      (fun j => P.threshold (P.state a p).2 j ≤ (P.s : ℤ)*u) =
      Ico (-(P.left : ℤ)) ((eta a x : ℤ)-p) := by
    ext j
    rw [mem_filter,mem_Icc,mem_Ico]
    by_cases hj : -(P.left : ℤ) ≤ j ∧ j ≤ P.d
    · rw [threshold_eq h hp hj,mul_le_mul_iff_right₀ hs]
      have := inverse h x ((p : ℤ)+j).toNat
      omega
    · omega
  rw [offset,he,Int.card_Ico]
  omega

/-- A finite seed suffices for every step from an exceptional small center. -/
def seedSize (P : Shape) := P.s*P.left + P.w + 1

def seed (P : Shape) (p : ℕ) : P.State :=
  P.state (Form.lookup (P.initial P.seedSize)) p

theorem seed_eq (h : P.form.Run a) {p : ℕ} (hp : p ≤ P.s*P.left) :
    P.seed p = P.state a p := by
  rw [seed,state,state]
  congr 1
  unfold pack
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have hb : ((p : ℤ)+((i : ℤ)-P.left)).toNat < P.seedSize := by
    unfold size at hi
    unfold seedSize
    omega
  have ha : Form.lookup (P.initial P.seedSize) ((p : ℤ)+((i : ℤ)-P.left)).toNat =
      a ((p : ℤ)+((i : ℤ)-P.left)).toNat := by
    exact initial_eq h _ _ hb.le
  simp only [sigma,eta,ha]

/-- Compute the thresholds once per parent, then reuse them for each
child cell. They are scaled by s, so the test involves no division. -/
def thresholds (P : Shape) (v : P.Window) : Multiset ℤ :=
  (Icc (-(P.left : ℤ)) (P.d : ℤ)).val.map (P.threshold v)

def scan (P : Shape) (ts : Multiset ℤ) (u : ℤ) : ℤ :=
  (↑(ts.filter (fun t => t ≤ (P.s : ℤ)*u)).card : ℤ) - P.left

theorem scan_eq (P : Shape) (v : P.Window) (u : ℤ) :
    P.scan (P.thresholds v) u = P.offset v u := by
  rw [scan,thresholds,Multiset.filter_map,Multiset.card_map]
  rfl

def step (P : Shape) (v : P.State) (r : Fin P.s) : P.State :=
  if v.1.val < P.left then P.seed (P.s*v.1.val+r.val)
  else let ts := P.thresholds v.2
       (⟨P.left,by omega⟩,P.pack (fun z =>
         let u := (r.val : ℤ)+z
         u - (P.s : ℤ)*P.scan ts u))

theorem step_eq (h : P.form.Run a) (p : ℕ) (r : Fin P.s) :
    P.step (P.state a p) r = P.state a (P.s*p+r.val) := by
  have hr := r.isLt
  have hv : (P.state a p).1.val = min p P.left := rfl
  by_cases hp : p < P.left
  · rw [step,hv,min_eq_left hp.le,ite_eq_left hp]
    apply seed_eq h
    have := Nat.mul_le_mul_left P.s hp
    rw [Nat.mul_succ] at this
    omega
  have hp' : P.left ≤ p := by omega
  have hq := Nat.le_mul_of_pos_left p (show 0 < P.s by omega)
  rw [step,ite_eq_right (by omega : ¬(P.state a p).1.val < P.left)]
  apply Prod.ext
  · exact Fin.ext (show P.left = min (P.s*p+r.val) P.left by omega)
  · conv_rhs => unfold state
    unfold pack
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn]
    let u := (r.val : ℤ)+((i : ℤ)-P.left)
    have hu : -(P.left : ℤ) ≤ u ∧ u < (P.w : ℤ)+P.s := by
      unfold size at hi; unfold u; omega
    let x := ((↑(P.s*p+r.val) : ℤ)+((i : ℤ)-P.left)).toNat
    have hx : (x : ℤ) = (P.s : ℤ)*p+u := by
      unfold x u
      rw [Nat.cast_add,Nat.cast_mul]
      have hc : (p : ℤ) ≤ (P.s : ℤ)*p := by exact_mod_cast hq
      omega
    have he : u-(P.s : ℤ)*P.scan (P.thresholds (P.state a p).2) u = P.sigma a x := by
      rw [scan_eq,offset_eq h hp' hu hx,sigma,hx]
      ring
    exact Fin.ext (congrArg (fun t : ℤ => min t.toNat P.cap.toNat) he)

end Greedy.AP.Shape