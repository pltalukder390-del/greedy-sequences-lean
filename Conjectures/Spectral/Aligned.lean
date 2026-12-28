module

public import Conjectures.Spectral.Drift
public import Conjectures.Spectral.Machine
public import Conjectures.Greedy.Blocks

/-!
# Two ways to align gap blocks

A finite kernel for the parity of the terms aligns gaps at fixed ranks.
The three-state automaton aligns the same gaps at their actual locations.
The two origins can differ by any prescribed nonnegative offset.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spectral

variable {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ} {b : ℕ} {f : ℕ → ℤ}

def delta (a : ℕ → ℤ) (i : ℕ) : ℤ := a (i+1)-a i

def GapBlocks (b : ℕ) (a : ℕ → ℤ) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (key : ℕ → σ) (pad : ℕ),
    ∀ p q, key p = key q → ∀ k r : ℕ, r+pad < b^k →
      delta a (b^k*p+r) = delta a (b^k*q+r)

theorem gap_blocks (hs : FiniteBlocks b f) {c : ℕ}
    (hf : ∀ n, f (n+c) = delta a n) : GapBlocks b a := by
  obtain ⟨σ,fin,key,blocks⟩ := hs
  refine ⟨σ,fin,key,c,fun p q he k r hr => ?_⟩
  simpa only [← Nat.add_assoc,hf] using blocks _ _ he k _ hr

theorem parity_blocks (h : (pair t ht).Run a) (hs : FiniteBlocks b (fun n => f n % 2))
    {c : ℕ} (hf : ∀ n, f (n+c) = a n) : GapBlocks b a := by
  obtain ⟨σ,fin,key,blocks⟩ := hs
  refine ⟨σ,fin,key,c+1,fun p q he k r hr => ?_⟩
  have h0 := blocks _ _ he k (r+c) (by omega)
  have h1 := blocks _ _ he k (r+1+c) (by omega)
  simp only [← Nat.add_assoc,hf] at h0 h1
  have := gap h (b^k*p+r)
  have := gap h (b^k*q+r)
  have := h.inc (show b^k*p+r < b^k*p+r+1 by omega)
  have := h.inc (show b^k*q+r < b^k*q+r+1 by omega)
  unfold delta
  omega

theorem same_bits (h : (pair t ht).Run a) {x y : ℕ} (he : mark a x = mark a y)
    (k u : ℕ) (hu : u < radix t^k) :
    Occurs a (↑(radix t^k*x+u)) ↔ Occurs a (↑(radix t^k*y+u)) := by
  have hb := base_lb ht
  obtain ⟨w,hw⟩ := readDigits_surjective (b := radix t) (by omega) x
  obtain ⟨z,hz⟩ := readDigits_surjective (b := radix t) (by omega) y
  have same : (machine t).eval w = (machine t).eval z := by rw [eval h,eval h,hw,hz,he]
  obtain ⟨w',z',same',hw',hz'⟩ := equal_words (by omega) _ same k u hu
  rw [hw] at hw'
  rw [hz] at hz'
  rw [← hw',← hz',← recognizes h,← recognizes h,DFA.mem_accepts,DFA.mem_accepts,same']

private theorem small_gap (h : (pair t ht).Run a) (i : ℕ) :
    delta a i = 1 ↔ Occurs a (a i+1) := by
  constructor
  · intro he
    unfold delta at he
    exact ⟨i+1,by omega⟩
  rintro ⟨j,hj⟩
  have hij := h.inc.lt_iff_lt.mp (show a i < a j by omega)
  have := h.inc.monotone (show i+1 ≤ j from hij)
  have := h.inc (show i < i+1 by omega)
  unfold delta
  omega

theorem same_gaps (h : (pair t ht).Run a) {i j B : ℕ}
    (same : ∀ u : ℕ, u < B → (Occurs a (a i+u) ↔ Occurs a (a j+u)))
    (r : ℕ) (hr : 2*r+1 < B) :
    a (i+r)-a i = a (j+r)-a j ∧ delta a (i+r) = delta a (j+r) := by
  induction r with
  | zero =>
    have hp := same 1 (by omega)
    rw [Nat.cast_one,← small_gap h,← small_gap h] at hp
    have := h.inc (show i < i+1 by omega)
    have := h.inc (show j < j+1 by omega)
    have := gap h i
    have := gap h j
    unfold delta at *
    simp only [Nat.add_zero]
    omega
  | succ r ih =>
    obtain ⟨diff,d⟩ := ih (by omega)
    unfold delta at d
    rw [← Nat.add_assoc i,← Nat.add_assoc j]
    refine ⟨by omega,?_⟩
    let u := (a (i+r+1)-a i+1).toNat
    have := h.inc.monotone (show i ≤ i+r+1 by omega)
    have hu := Form.rise (p := a) (x := i) (B := 2) (r+1) (fun s _ _ => gap h s)
    rw [← Nat.add_assoc,Nat.cast_succ] at hu
    have hp := same u (by unfold u; omega)
    rw [show a i+u = a (i+r+1)+1 by unfold u; omega,
      show a j+u = a (j+r+1)+1 by unfold u; omega,← small_gap h,← small_gap h] at hp
    have := gap h (i+r+1)
    have := gap h (j+r+1)
    have := h.inc (show i+r+1 < i+r+1+1 by omega)
    have := h.inc (show j+r+1 < j+r+1+1 by omega)
    unfold delta at *
    omega

/-- For each rank offset r, a selected position (b+1)p has exactly
the zero-based index bp+r. -/
theorem anchor (h : (pair t ht).Run a) (r : ℕ) :
    ∃ p : ℕ, a (radix t*p+r) = ↑((radix t+1)*p) := by
  let b := radix t
  obtain ⟨i,_,_,_,he,_⟩ := both_signs h ((b+1)*(r+1)-1)
  change err b a i = _ at he
  have hb : 0 < b := by have := base_lb ht; unfold b; omega
  have hre : ((b:ℤ)+1)*((r:ℤ)+1) = err b a i := by
    rw [he, Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (b+1)*(r+1)))]
    push_cast
    ring
  have q : a i = ((b:ℤ)+1)*(a i-i+r) := by
    unfold err at hre
    linarith
  have hi := h.growth i
  let p := (a i-i+r).toNat
  have hp : (p:ℤ) = a i-i+r := by unfold p; omega
  rw [← hp,add_mul,one_mul] at q
  have heq : b*p+r = i := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,Nat.cast_mul]
    omega
  refine ⟨p,?_⟩
  change a (b*p+r) = ↑((b+1)*p)
  rw [heq,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul,q]

theorem square_lift (h : (pair t ht).Run a) (i k : ℕ) :
    ∃ j, a j = (radix t:ℤ)^(2*k)*a i ∧ err (radix t) a j = err (radix t) a i := by
  induction k with
  | zero => exact ⟨i,by simp⟩
  | succ k ih =>
    obtain ⟨j,hj,ej⟩ := ih
    obtain ⟨l,hl,el⟩ := lift_term h j
    obtain ⟨m,hm,em⟩ := lift_term h l
    refine ⟨m,?_,by omega⟩
    rw [hm,hl,hj,show 2*(k+1) = 2*k+2 by omega,pow_add]
    ring

theorem scaled_anchor (h : (pair t ht).Run a) {r p : ℕ}
    (orig : a (radix t*p+r) = ↑((radix t+1)*p)) (k : ℕ) :
    a (radix t^(2*k)*(radix t*p)+r) = ↑(radix t^(2*k)*((radix t+1)*p)) := by
  obtain ⟨j,hj,ej⟩ := square_lift h (radix t*p+r) k
  rw [orig] at hj
  unfold err at ej
  rw [orig,hj] at ej
  have eq : j = radix t^(2*k)*(radix t*p)+r := by
    apply Int.ofNat_inj.mp
    push_cast at *
    apply mul_left_cancel₀ (by positivity : (radix t:ℤ)+1 ≠ 0)
    linarith only [ej]
  rw [← eq,hj,← Nat.cast_pow,← Nat.cast_mul]

end Greedy.Spectral
