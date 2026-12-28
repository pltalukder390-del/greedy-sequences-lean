module

public import Conjectures.Progressions.Counterexample
public import Conjectures.Progressions.Automatic

/-!
# The equally spaced family

The deviation from the natural Beatty reference sequence is bounded and
automatic in the term index. The binary specialization includes Thanh's
Conjectures 1.21 and 2.20(a). The companion counterexample resolves 2.20(b).
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.AP

/-- The bounds for all equally spaced sums, with both maximum values
and both transducer outputs indexed by the positive index in the book. -/
theorem progression (P : Shape) :
    (∃! a, P.form.Run a) ∧
    ∀ a, P.form.Run a →
      (∀ i, 0 ≤ P.deviation a i ∧ P.deviation a i ≤ P.moment-1) ∧
      (∀ k, 1 ≤ k → a (k-1) = (((P.s : ℤ)+1)*k-1)/(P.s : ℤ) - P.delta a k) ∧
      (∀ k, 0 ≤ P.delta a k ∧ P.delta a k ≤ P.cap / (P.s : ℤ)) ∧
      P.deviation a 0 = P.moment-1 ∧ P.delta a (P.cap.toNat+1) = P.cap / (P.s : ℤ) ∧
      AutomaticOutput P.s (P.delta a) ∧ AutomaticOutput P.s (P.bias a) :=
  ⟨⟨_,P.infinite_run,fun _ h => h.unique P.infinite_run⟩, fun _ h =>
    ⟨Shape.sharp_deviation h, fun _ hk => Shape.delta_formula h hk, Shape.sharp_delta h,
      (Shape.maxima h).1, (Shape.maxima h).2, Shape.delta_automatic h, Shape.bias_automatic h⟩⟩

def two (d : ℕ) (hd : 1 ≤ d) : Shape := ⟨2,d,le_rfl,hd⟩

theorem conjecture_2_20_a (d : ℕ) (hd : 1 ≤ d) :
    (∃! a, (two d hd).form.Run a) ∧
    ∀ a, (two d hd).form.Run a →
      (∀ i, (two d hd).form.value a i = a i + a (i+d)) ∧
      ∀ i, ((d : ℤ)-1)/2 ≤ a i + a (i+d) - 3*((i : ℤ)+1) ∧
        a i + a (i+d) - 3*((i : ℤ)+1) ≤ (d : ℤ)-1 := by
  refine ⟨(progression _).1,fun a ha => ⟨Shape.two_value rfl a,fun i => ?_⟩⟩
  have h := Shape.two_deviation rfl ha i
  unfold Shape.deviation at h
  rw [Shape.two_value rfl] at h
  change (d : ℤ)-2 ≤ 2*(a i + a (i+d) - 3*((i : ℤ)+1)) ∧
    a i + a (i+d) - 3*((i : ℤ)+1) ≤ (d : ℤ)-1 at h
  omega

/-- The book's a(n) is a (n-1) here. The automaton reads n itself. -/
theorem conjecture_1_21 (d : ℕ) (hd : 1 ≤ d) :
    (∃! a, (two d hd).form.Run a) ∧
    ∀ a, (two d hd).form.Run a →
      ∃ Δ : ℕ → ℤ, Δ 0 = 0 ∧
      (∀ n, 1 ≤ n → a (n-1) = (3*(n : ℤ)-1)/2 - Δ n) ∧
      (∀ n, 0 ≤ Δ n ∧ Δ n ≤ (d : ℤ)/2) ∧ Δ (d+1) = (d : ℤ)/2 ∧
      AutomaticOutput 2 Δ := by
  refine ⟨(progression _).1,fun a ha => ⟨(two d hd).delta a,rfl,fun _ hn => Shape.delta_formula ha hn,
    Shape.two_delta rfl ha,?_,Shape.delta_automatic ha⟩⟩
  have hc : (two d hd).cap = (d : ℤ) := by
    rw [Shape.cap,Shape.two_moment (P := two d hd) rfl]
    simp [two]
  have hm := (Shape.maxima ha).2
  rw [hc,Int.toNat_natCast] at hm
  exact hm

/-- The first occupied offset and the one at j = s / gcd(s,d) have the
same residue. This supplies an entire family of counterexamples to 2.20(b). -/
theorem noncoprime_family (s d : ℕ) (hs : 3 ≤ s) (hd : 0 < d)
    (hg : 1 < Nat.gcd s d) :
    let P : Shape := ⟨s,d,by omega,hd⟩
    (∃ j, 0 < j ∧ j < s ∧ (j*d)%s = 0) ∧
    (∃! a, P.form.Run a) ∧
      ∀ a, P.form.Run a → ∀ i, 0 ≤ P.deviation a i ∧ P.deviation a i ≤ P.moment-1 := by
  intro P
  refine ⟨?_,(progression P).1,fun _ h => Shape.sharp_deviation h⟩
  have hs' : 0 < s := by omega
  have hgl := Nat.gcd_dvd_left s d
  refine ⟨s/Nat.gcd s d, Nat.div_pos (Nat.le_of_dvd hs' hgl) (by omega),
    Nat.div_lt_self hs' hg, Nat.mod_eq_zero_of_dvd ?_⟩
  obtain ⟨l,hl⟩ := Nat.gcd_dvd_right s d
  exact ⟨l, calc
    s / Nat.gcd s d * d = s / Nat.gcd s d * (Nat.gcd s d * l) :=
      congrArg (s / Nat.gcd s d * ·) hl
    _ = s*l := by rw [← Nat.mul_assoc,Nat.div_mul_cancel hgl]⟩

def consecutive (m : ℕ) (hm : 2 ≤ m) : Shape := ⟨m,1,hm,by decide⟩

/-- Both clauses of the original Conjecture 1.24, restricted to the two
families stated there. The consecutive case was already known. -/
theorem conjecture_1_24 :
    (∀ d (hd : 1 ≤ d), ∀ a, (two d hd).form.Run a →
      ∀ n : ℕ, 1 ≤ n → a (n-1) ≤ (3*(n : ℤ)-1)/2) ∧
    (∀ m (hm : 2 ≤ m), ∀ a, (consecutive m hm).form.Run a →
      (∀ i, (consecutive m hm).form.value a i = ∑ j ∈ Finset.range m, a (i+j)) ∧
      ∀ n : ℕ, 1 ≤ n → a (n-1) ≤ (n : ℤ) + ((n : ℤ)-1)/m) := by
  constructor
  · intro d hd a h n hn
    obtain ⟨Δ,_,eq,bd,_⟩ := (conjecture_1_21 d hd).2 a h
    rw [eq n hn]
    have := (bd n).1
    omega
  intro m hm a h
  refine ⟨fun i => ?_,fun n hn => ?_⟩
  · simpa [consecutive] using (consecutive m hm).value a i
  have he := Shape.delta_formula h hn
  have hl := (Shape.sharp_delta h n).1
  have hs : (m : ℤ) ≠ 0 := by omega
  have eq : ((m : ℤ)+1)*n-1 = (n : ℤ)-1+(m : ℤ)*n := by ring
  rw [show (consecutive m hm).s = m by rfl,eq,Int.add_mul_ediv_left _ _ hs] at he
  omega

end Greedy.AP
