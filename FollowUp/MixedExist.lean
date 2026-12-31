module

public import FollowUp.MixedRoom

/-!
# Existence with a nonidentity final coefficient
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

variable {F Q : Form} {a : ℕ → ℤ} {n w : ℕ}

def joint (F Q : Form) (a : ℕ → ℤ) (n t : ℕ) :=
  0<t ∧ Allowed F a (n+1) (a n+t) ∧ Allowed Q a (n+1) (a n+t)

theorem joint.transfer {b : ℕ → ℤ} {t : ℕ} (u : joint F Q a n t)
    (same : ∀ j<n+1, a j=b j) : joint F Q b n t := by
  unfold joint
  rw [← same n (by omega)]
  exact ⟨u.1,u.2.1.transfer same,u.2.2.transfer same⟩

/-- Large trials work for the second rule and leave room for the first.
The slope of the second expression is unrestricted in this lemma. -/
theorem large_trial (room : Room F w) (nz : Q.last≠1)
    (inc : StrictMono a) (pos : ∀ i, 0<a i) (n : ℕ) :
    ∃ t, joint F Q a n t := by
  obtain ⟨j,_,bound⟩ := exists_max_image (range (n+2)) (Q.value a)
    ⟨n,mem_range.mpr (by omega)⟩
  let k := n+1-Q.d
  let b := ∑ t ∈ range Q.d, Q.c t*a (k+t)
  let c := max (max (a n) (Q.value a j)) (max b (-b))+1
  have hi : a n<c ∧ Q.value a j<c ∧ b<c ∧ -b<c := by unfold c; omega
  obtain ⟨r,_,ok⟩ := room a inc pos n c hi.1
  let x := c+↑r
  have top : a n<x ∧ Q.value a j<x ∧ b<x ∧ -b<x := by unfold x; omega
  have xpos := (pos n).trans top.1
  refine ⟨(x-a n).toNat,?_⟩
  unfold joint
  rw [show a n+↑(x-a n).toNat=x by omega]
  refine ⟨by omega,ok,?_⟩
  intro l hl
  rw [show l=k by unfold k; omega]
  have t : Q.trial a k x<0 ∨ x<Q.trial a k x := by
    change b+Q.last*x<0 ∨ x<b+Q.last*x
    have := Q.last_ne
    by_cases v : Q.last<0
    · have u := mul_le_mul_of_nonneg_right (show Q.last≤ -1 by omega) xpos.le
      left
      linarith [top.2.2.1]
    have u := mul_le_mul_of_nonneg_right (show 2≤Q.last by omega) xpos.le
    right
    linarith [top.2.2.2]
  refine ⟨?_,by omega,?_⟩
  · intro i li
    have := bound i (mem_range.mpr (by unfold k at li; omega))
    omega
  intro i li
  have u := inc.monotone (show i≤n by unfold k at li; omega)
  have := pos i
  omega

noncomputable def offset (F Q : Form) (a : ℕ → ℤ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, joint F Q a n t then Nat.find h else 1

theorem offset_pos (F Q : Form) (a : ℕ → ℤ) (n : ℕ) :
    0<offset F Q a n := by
  classical
  unfold offset
  split
  next h => exact (Nat.find_spec h).1
  decide

noncomputable def grow (F Q : Form) (n : ℕ) (old : ∀ i, i<n → ℤ) : ℤ :=
  match n with
  | 0 => 1
  | i+1 =>
    let b (j : ℕ) := if h : j<i+1 then old j h else 0
    b i + offset F Q b i

noncomputable def chain (F Q : Form) : ℕ → ℤ :=
  Nat.strongRec (motive:=fun _ => ℤ) (grow F Q)

theorem chain_step (F Q : Form) (i : ℕ) :
    let a := chain F Q
    a i<a (i+1) ∧ ((∃ t, joint F Q a i t) →
      Allowed F a (i+1) (a (i+1)) ∧ Allowed Q a (i+1) (a (i+1)) ∧
      ∀ t, joint F Q a i t → a (i+1)≤a i+t) := by
  classical
  let a := chain F Q
  let b (j : ℕ) := if j<i+1 then a j else 0
  have eq (j : ℕ) (hj : j<i+1) : b j=a j := by unfold b; rw [ite_eq_left hj]
  have e : a (i+1)=b i + offset F Q b i := by
    unfold a chain
    rw [Nat.strongRec_eq]
    simp only [grow,b,a,chain,dite_eq_ite]
  rw [eq i (by omega)] at e
  change a i<a (i+1) ∧ _
  have pos := offset_pos F Q b i
  refine ⟨by omega,?_⟩
  rintro ⟨t,ht⟩
  have rev := fun j hj => (eq j hj).symm
  have ok : ∃ t, joint F Q b i t := ⟨t,ht.transfer rev⟩
  rw [offset,dite_eq_left ok] at e
  have hit := (Nat.find_spec ok).transfer eq
  unfold a at e
  refine ⟨?_,?_,?_⟩
  · rw [e]; exact hit.2.1
  · rw [e]; exact hit.2.2
  intro t tr
  have m := Nat.find_min' ok (tr.transfer rev)
  omega


theorem survives (room : Room F w) (nz : Q.last≠1) :
    Run F Q (chain F Q) := by
  let a := chain F Q
  have first : a 0=1 := by unfold a chain; rw [Nat.strongRec_eq]; rfl
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun i => (chain_step F Q i).1
  have pos (i : ℕ) : 0<a i := (show 0<a 0 by omega).trans_le (inc.monotone (Nat.zero_le i))
  have good (i : ℕ) := (chain_step F Q i).2 (large_trial room nz inc pos i)
  refine ⟨first,inc,?_,?_⟩
  · intro n hn
    obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
    exact ⟨(good i).1,(good i).2.1⟩
  intro i x lo u v
  have tr : joint F Q a i (x-a i).toNat := by
    change a i<x at lo
    unfold joint
    rw [show a i+↑(x-a i).toNat=x by omega]
    exact ⟨by omega,u,v⟩
  have s := (good i).2.2 _ tr
  unfold a at s
  omega

theorem unique_survival (room : Room F w) (nz : Q.last≠1) :
    ∃! a, Run F Q a :=
  ⟨_,survives room nz,fun _ r => r.unique (survives room nz)⟩

end Greedy.Mixed
