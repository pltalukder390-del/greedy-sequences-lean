module

public import Conjectures.Traps.Bound

/-!
# A finite test on the original output sequence

For p ≤ W = b^k, a mismatch of shift p inside block n depends only on
the two consecutive states at n and n+1. Hence finite support can be
tested by the preceding depth bound, with no machine construction in
the executable definition.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Trap

variable {σ : Type} {b k p : ℕ} {key : ℕ → σ} {P : ℕ → Prop}

def BadBlock (P : ℕ → Prop) (W p n : ℕ) : Prop :=
  ∃ r < W, ¬ (P (W*n+r) ↔ P (W*n+r+p))

theorem Reads.neighbor (h : Reads b key P) {n m : ℕ}
    (e₀ : key n = key m) (e₁ : key (n+1) = key (m+1)) {r : ℕ}
    (hr : r < b^k+b^k) : key (b^k*n+r) = key (b^k*m+r) := by
  by_cases lo : r < b^k
  · exact h.block e₀ lo
  have eq (u : ℕ) : b^k*u+r = b^k*(u+1)+(r-b^k) := by rw [Nat.mul_succ]; omega
  rw [eq,eq m]
  exact h.block e₁ (by omega)

theorem Reads.pairs (h : Reads b key P) (hp : p ≤ b^k) :
    Reads b (fun n => (key n,key (n+1))) (BadBlock P (b^k) p) := by
  refine ⟨h.radix,?_,?_⟩
  · intro n m eq r hr
    have e₀ : key n = key m := congrArg Prod.fst eq
    have e₁ : key (n+1) = key (m+1) := congrArg Prod.snd eq
    refine Prod.ext (h.step _ _ e₀ _ hr) ?_
    change key (b*n+r+1) = key (b*m+r+1)
    rw [add_assoc,add_assoc (b*m)]
    simpa only [pow_one] using h.neighbor (k := 1) (r := r+1) e₀ e₁ (by rw [pow_one]; omega)
  intro n m eq
  have e₀ : key n = key m := congrArg Prod.fst eq
  have e₁ : key (n+1) = key (m+1) := congrArg Prod.snd eq
  unfold BadBlock
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  have a := h.out _ _ (h.block e₀ hr)
  have c := h.out _ _ (h.neighbor (r := r+p) (k := k) e₀ e₁ (by omega))
  rw [a,Nat.add_assoc,Nat.add_assoc (b^k*m),c]

/-- For a fixed candidate p, this one finite interval is sufficient. -/
theorem Reads.fixed [Fintype σ] (h : Reads b key P) (hp : p ≤ b^k)
    {L : ℕ} (cap : Fintype.card σ * Fintype.card σ ≤ L) :
    (∃ t, PeriodFrom P t p) ↔
      ∀ n < b^L*b^L, b^L ≤ n → ¬ BadBlock P (b^k) p n := by
  have pos : 0 < b := by have := h.radix; omega
  have width := pow_pos pos k
  have size : Fintype.card (σ × σ) ≤ L := by rwa [Fintype.card_prod]
  constructor
  · rintro ⟨t,per⟩
    have tail : ∃ T, ∀ n ≥ T, ¬ BadBlock P (b^k) p n := by
      refine ⟨t,?_⟩
      rintro n hn ⟨r,_,bad⟩
      exact bad (per _ (hn.trans ((Nat.le_mul_of_pos_left n width).trans (Nat.le_add_right ..))))
    exact fun n _ hn => (h.pairs hp).finite_support size tail n hn
  intro passed
  have tail := (h.pairs hp).test_range size (pow_pos pos L) (fun n lo hi => passed n hi lo)
  refine ⟨b^k*b^L,fun x hx => ?_⟩
  have hi : b^L ≤ x/b^k := (Nat.le_div_iff_mul_le width).mpr (by rw [mul_comm]; exact hx)
  by_contra bad
  apply tail _ hi
  exact ⟨_,Nat.mod_lt x width,by rwa [Nat.div_add_mod]⟩

/-- Finite search bound. It is intentionally coarse: software may use a
smaller correct digit machine or work directly with pairs of states. -/
def scan (b N : ℕ) (out : ℕ → Bool) : Bool :=
  let L := N*N
  let B := b^L
  let W := b^(L+N)
  decide (∃ d < N+1, 0 < d ∧
    ∀ n < B*B, B ≤ n → ∀ r < W, out (W*n+r) = out (W*n+r+B*d))

theorem Reads.scan_iff [Fintype σ] (h : Reads b key P)
    {N : ℕ} (cap : Fintype.card σ ≤ N) {out : ℕ → Bool} (ho : ∀ n, out n = true ↔ P n) :
    scan b N out = true ↔ Eventual P := by
  classical
  let L := N*N
  let B := b^L
  let W := b^(L+N)
  have size : Fintype.card σ * Fintype.card σ ≤ L := Nat.mul_le_mul cap cap
  have pos : 0 < B := pow_pos (by have := h.radix; omega) _
  have wide (d : ℕ) (hd : d ≤ N) : B*d ≤ W := by
    unfold W B
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (hd.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left h.radix N)))
  simp only [scan,decide_eq_true_eq]
  constructor
  · rintro ⟨d,hd,nonzero,ok⟩
    have test : ∀ n < B*B, B ≤ n → ¬ BadBlock P W (B*d) n := by
      rintro n hi lo ⟨r,hr,bad⟩
      exact bad (by rw [← ho,← ho,ok n hi lo r hr])
    obtain ⟨t,per⟩ := (h.fixed (wide d (by omega)) size).mpr test
    exact ⟨t,B*d,Nat.mul_pos pos nonzero,per⟩
  intro per
  obtain ⟨d,hd,le,v⟩ := h.small_period per size
  have ok := (h.fixed (wide d (by omega)) size).mp v
  refine ⟨d,by omega,hd,fun n hi lo r hr => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [ho,ho]
  exact not_not.mp (fun bad => ok n hi lo ⟨r,hr,bad⟩)

end Greedy.Trap
