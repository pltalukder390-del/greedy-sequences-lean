module

public import Conjectures.Greedy.ExactPeriod
public import Conjectures.Orbit.Return
public import Conjectures.Orbit.Recurrence

/-!
# Pure periodicity and exact period of (p,1-p) for every integer p ≥ 2

Put H=p-1. The least gap period is twice the first return time to
the composition consisting entirely of ones. There is exactly one gap
p per period, at the end. No assumption about a simulated prefix is used.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Orbit

def fstGap : Parts → ℕ
  | [] => 0
  | x::_ => x

def sndGap : Parts → ℕ
  | [] => 0
  | [x] => x+1
  | _::y::_ => y

def weight (w : Parts) : ℕ := fstGap w + sndGap w

def distance (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => distance H t + weight (atTime H t)

section
variable {H : ℕ} {hH : 0 < H} {a : ℕ → ℤ} {i t : ℕ} {u : Parts}

theorem gap_pair (h : (form H hH).Run a) (t : ℕ) :
    a (2*t+1)-a (2*t) = fstGap (atTime H t) ∧
    a (2*t+1+1)-a (2*t+1) = sndGap (atTime H t) := by
  have hc := chain_time h t
  have hv := time_valid H t
  generalize atTime H t = w at hc hv ⊢
  match w with
  | [] => have := hv.1; simp at this; omega
  | [x] =>
    have hx : x = H := by simpa using hv.1
    rw [Chain] at hc
    have he := occupied (i := 2*t+1) (j := 2*t) h (by omega)
    exact ⟨hc.1,by rw [sndGap]; omega⟩
  | x::y::w =>
    rw [Chain,Chain] at hc
    exact ⟨hc.1,hc.2.1⟩

theorem gap_bounds (hH : 0 < H) (hu : Valid H u) :
    fstGap u ≤ H ∧ (sndGap u = H+1 ↔ u = [H]) := by
  have hs := hu.1
  match u with
  | [] => simp at hs; omega
  | [x] => have hx : x = H := by simpa using hs
           simp [hx,fstGap,sndGap]
  | x::y::w =>
    simp only [List.sum_cons] at hs
    simp [fstGap,sndGap]
    omega

theorem prefix_distance (h : (form H hH).Run a) (t : ℕ) :
    a (2*t) = a 0 + distance H t := by
  induction t with
  | zero => simp [distance]
  | succ t ih =>
    have hp := gap_pair h t
    rw [show 2*(t+1) = 2*t+1+1 by omega,distance,weight]
    omega

private theorem parity (i : ℕ) : ∃ t, i = 2*t ∨ i = 2*t+1 := ⟨i/2,by omega⟩

theorem repeats (h : (form H hH).Run a) (i : ℕ) :
    let L := 2*firstReturn H hH
    a (i+L+1)-a (i+L) = a (i+1)-a i := by
  let E := firstReturn H hH
  have he (t : ℕ) := gap_pair h (t+E)
  have he' (t : ℕ) : atTime H (t+E) = atTime H t := time_cycle hH t
  obtain ⟨t,rfl|rfl⟩ := parity i
  · change a (2*t+2*E+1)-a (2*t+2*E) = _
    rw [show 2*t+2*E = 2*(t+E) by omega,(he t).1,he',(gap_pair h t).1]
  · change a (2*t+1+2*E+1)-a (2*t+1+2*E) = _
    rw [show 2*t+1+2*E = 2*(t+E)+1 by omega,(he t).2,he',(gap_pair h t).2]

theorem shift (h : (form H hH).Run a) (i : ℕ) :
    a (i+2*firstReturn H hH) = a i + distance H (firstReturn H hH) := by
  induction i with
  | zero => rw [zero_add,prefix_distance h]
  | succ i ih =>
    rw [show i+1+2*firstReturn H hH = i+2*firstReturn H hH+1 by omega]
    have hh := repeats h i
    dsimp only at hh
    omega

theorem max_gap_iff (h : (form H hH).Run a) (hi : i < 2*firstReturn H hH) :
    a (i+1)-a i = (H:ℤ)+1 ↔ i+1 = 2*firstReturn H hH := by
  obtain ⟨t,ht⟩ := parity i
  have hp := gap_pair h t
  have hb := gap_bounds hH (time_valid H t)
  have hm := hb.2.trans (last_singleton hH (show t < firstReturn H hH by omega))
  rcases ht with rfl|rfl
  · omega
  · omega

theorem exact (h : (form H hH).Run a) :
    ExactPeriod a (H+1) (2*firstReturn H hH) (distance H (firstReturn H hH)) := by
  have hp : 0 < 2*firstReturn H hH := by have := (return_spec hH).1; omega
  exact ⟨hp,shift h,repeats h,fun _ hi => max_gap_iff h hi,
    divides_of_marker hp (repeats h) (fun _ hi => max_gap_iff h hi)⟩

theorem period_bound (hH : 0 < H) : 2*firstReturn H hH ≤ 2^H := by
  have he : 2^H = 2*2^(H-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hH,pow_succ,Nat.mul_comm]
  rw [he]
  exact Nat.mul_le_mul_left _ (return_bound hH)

end

/-- General answer to the backward pair question via a finite permutation.
Here p is the positive first coefficient in the source. -/
theorem backward_exact (p : ℤ) (hp : 2 ≤ p) :
    let H := (p-1).toNat
    let E := firstReturn H (by unfold H; omega)
    (∃! a, (Unit.backward p hp).Run a) ∧ 2*E ≤ 2^H ∧
      ∀ a, (Unit.backward p hp).Run a →
        (∀ i, a (i+1)-a i ≤ p) ∧ ExactPeriod a p (2*E) (distance H E) := by
  intro H E
  have h := Unit.backward_infinite hp
  have hH : 0 < H := by unfold H; omega
  have he : (H:ℤ)+1 = p := by unfold H; omega
  have hf : Unit.backward p hp = form H hH := by unfold form; simp only [he]
  refine ⟨⟨_,h,fun _ ha => ha.unique h⟩,period_bound hH,fun _ ha =>
    ⟨Unit.backward_gaps ha,?_⟩⟩
  rw [hf] at ha
  rw [← he]
  exact exact ha

end Greedy.Orbit
