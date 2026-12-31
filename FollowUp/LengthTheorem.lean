module

public import FollowUp.LongParity

/-!
# Classification for any two lengths of consecutive sums

Each window starts contributing as soon as all of its entries have
been selected. The equal-length case uses the single-form theorem.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LongPair
open Several Successive Finset
open Thirds (seq)

variable {F G : Form} {a : ℕ → ℤ} {r s : ℕ}

theorem repeat_rule (p : Positive F) (h : F.Run a) : Run F F a := by
  have ok (n : ℕ) : Allowed F a n (a n) := by
    rintro k rfl
    exact h.accepts k
  refine ⟨p.first_term h,h.inc,fun n _ => ⟨ok n,ok n⟩,?_⟩
  intro i x lo u _
  by_cases small : i+1 < F.d
  · rw [h.init i (by omega)] at lo
    rw [h.init _ small]
    omega
  obtain ⟨k,hk⟩ : ∃ k, k+F.d=i+1 := ⟨i+1-F.d,by omega⟩
  have v := h.least k x (by simpa [hk]) (u k hk)
  rwa [hk] at v

theorem diagonal (hr : 2 ≤ r) (h : Run (consecutive r) (consecutive r) a) :
    Trap.Eventual (fun n => Occurs a n) ↔ r=2 := by
  have p : Positive (consecutive r) :=
    ⟨(is_rule hr).wide,by exact Int.zero_lt_one,(is_rule hr).last,(is_rule hr).nonnegative⟩
  rw [h.unique (repeat_rule p p.survives),Trap.periodic_iff_gaps p.survives,
    p.classification p.survives]
  change (r-1=1 ∧ (1:ℤ)=1 ∧ (1:ℤ)=1) ↔ r=2
  omega

theorem cancellation (n : ℕ) : ∑ j ∈ range (2*n), Thirds.sign j=0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    unfold Thirds.sign
    split_ifs <;> omega

theorem even_run (hs : 2 ≤ s) (even : s%2=0) :
    Run (consecutive 2) (consecutive s) seq := by
  apply Thirds.from_sum (is_rule le_rfl) (is_rule hs) ⟨rfl,rfl,rfl⟩
  change 3 ∣ Thirds.score (consecutive s) Thirds.sign
  rw [Weighted.full_score (by omega),show s=2*(s/2) by omega,cancellation]
  exact dvd_zero _

theorem seq_period : Trap.Eventual (fun n => Occurs seq n) := by
  refine ⟨1,3,by decide,?_⟩
  intro i hi
  simp only [Thirds.occurs]
  omega

theorem ordered (hr : 2 ≤ r) (rs : r ≤ s) (h : Run (consecutive r) (consecutive s) a)
    (ev : Trap.Eventual (fun n => Occurs a n)) : r=2 ∧ s%2=0 := by
  rcases rs.eq_or_lt with e|lt
  · subst s
    have := (diagonal hr h).mp ev
    omega
  rcases hr.eq_or_lt with e|gt
  · subst r
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    exact ⟨rfl,necessary (by omega) h ev⟩
  exact (Weighted.lengths gt lt h ev).elim

theorem formula (hr : 2 ≤ r) (hs : 2 ≤ s) (h : Run (consecutive r) (consecutive s) a)
    (p : min r s=2 ∧ max r s%2=0) : a=seq := by
  rcases le_total r s with rs|sr
  · have e : r=2 := by omega
    subst r
    exact h.unique (even_run hs (by omega))
  have e : s=2 := by omega
  subst s
  exact h.swap.unique (even_run hr (by omega))

theorem classification (hr : 2 ≤ r) (hs : 2 ≤ s)
    (h : Run (consecutive r) (consecutive s) a) :
    Trap.Eventual (fun n => Occurs a n) ↔ min r s=2 ∧ max r s%2=0 := by
  constructor
  · intro ev
    rcases le_total r s with rs|sr
    · rw [min_eq_left rs,max_eq_right rs]
      exact ordered hr rs h ev
    rw [min_eq_right sr,max_eq_left sr]
    exact ordered hs sr h.swap ev
  intro p
  rw [formula hr hs h p]
  exact seq_period

theorem gap_classification (hr : 2 ≤ r) (hs : 2 ≤ s)
    (h : Run (consecutive r) (consecutive s) a) :
    PeriodicGaps a ↔ min r s=2 ∧ max r s%2=0 := by
  rw [← classification hr hs h]
  constructor
  · intro gaps
    obtain ⟨_,_,_,hh,hq,shift⟩ := Trap.shift_of_gaps h.inc gaps
    exact Trap.periodic_of_match hq (shift.tail hh hq)
  intro ev
  obtain ⟨_,_,_,hh,_,shift⟩ := Centers.term_period h ev
  exact Trap.gaps_of_shift hh shift

theorem periods (hr : 2 ≤ r) (hs : 2 ≤ s)
    (h : Run (consecutive r) (consecutive s) a) {p : ℕ} (hp : 0 < p) :
    (∃ t : ℕ, ∀ x : ℕ, t ≤ x → (Occurs a x ↔ Occurs a ↑(x+p))) ↔
      min r s=2 ∧ max r s%2=0 ∧ 3 ∣ p := by
  constructor
  · rintro ⟨t,v⟩
    have u := (classification hr hs h).mp ⟨t,p,hp,v⟩
    refine ⟨u.1,u.2,?_⟩
    have eq := v (3*(t+1)) (by omega)
    rw [formula hr hs h u,Thirds.occurs,Thirds.occurs] at eq
    omega
  rintro ⟨l,e,d⟩
  refine ⟨1,fun x hx => ?_⟩
  rw [formula hr hs h ⟨l,e⟩,Thirds.occurs,Thirds.occurs]
  omega

theorem complete (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃! a, Run (consecutive r) (consecutive s) a ∧
      (Trap.Eventual (fun n => Occurs a n) ↔ min r s=2 ∧ max r s%2=0) ∧
      (Trap.Eventual (fun n => Occurs a n) ↔ a=seq) := by
  have h := exists_run (is_rule hr).forward (is_rule hs).forward
  refine ⟨_,⟨h,classification hr hs h,fun v => formula hr hs h ((classification hr hs h).mp v),
    ?_⟩,fun _ q => q.1.unique h⟩
  intro eq
  rw [eq]
  exact seq_period

end Greedy.LongPair
