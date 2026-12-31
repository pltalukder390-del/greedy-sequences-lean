module

public import FollowUp.ThirdsPartner

/-!
# Backwards propagation through a sum at distance three

Once all the first outputs beyond index i are multiples of three, the
alternation of residues on a clean tail propagates down to index i+1.
If the second rule also outputs a multiple of three at i, its first
coefficient forces the missing residue relation at i itself.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several Finset

variable {a : ℕ → ℤ} {F G : Form} {z : ℤ} {i j : ℕ}

def Good (a : ℕ → ℤ) (i : ℕ) := ¬ 3 ∣ a i ∧ 3 ∣ a i+a (i+1)

theorem beyond (h : Run F G a) (f : Rule F) (t : Tail a (z+1) 0)
    (late : z < F.value a i) : 3 ∣ F.value a i := by
  by_contra ne
  exact h.omit f.forward ⟨i,rfl⟩ ((t _ (by omega)).mpr (by omega))

theorem backwards (h : Run F G a) (f : Rule F) (head : 0 < F.c 0)
    (s : F.slope=2) (len : F.d=3) (t : Tail a (z+1) 0) (v : F.value a i=z) :
    ∀ j > i, Good a j := by
  have eq (k : ℕ) (later : i < k) : 3 ∣ a k + a (k+3) := by
    have p := beyond h f t (v ▸ f.ordered h.inc later : z < F.value a k)
    rwa [end_eval f head s,len] at p
  have step (n : ℕ) : ∀ k > i, z.toNat ≤ k+n → Good a k := by
    induction n with
    | zero =>
      intro k _ hk
      have := h.growth k
      have lo : z+1 ≤ a k := by omega
      have := (t _ lo).mp ⟨_,rfl⟩
      have := t.alternate h lo
      unfold Good
      omega
    | succ n ih =>
      intro k hk le
      have u := ih (k+3) (by omega) (by omega)
      have p := eq k hk
      have q := eq (k+1) (by omega)
      unfold Good at u ⊢
      rw [show k+1+3=k+3+1 by omega] at q
      omega
  exact fun j hj => step z.toNat j hj (by omega)

theorem match_after (tail : ∀ j > i, Good a j) (n : ℕ) (pn : 0 < n) :
    3 ∣ a (i+n)-a (i+2+n) := by
  have p := (tail (i+n) (by omega)).2
  have q := (tail (i+n+1) (by omega)).2
  rw [show i+2+n=i+n+1+1 by omega]
  omega

theorem cancel_after (g : Rule G) (tail : ∀ j > i, Good a j)
    (u : 3 ∣ G.value a i) (v : 3 ∣ G.value a (i+2)) :
    3 ∣ G.c 0*(a i-a (i+2)) := by
  have rest : 3 ∣ ∑ n ∈ (range G.d).erase 0, G.c n*(a (i+n)-a (i+2+n)) := by
    apply dvd_sum
    intro n hn
    exact dvd_mul_of_dvd_right (match_after tail _ (Nat.pos_of_ne_zero (mem_erase.mp hn).1)) _
  have p := dvd_sub u v
  unfold Form.value Form.trial at p
  rw [add_sub_add_comm,← sum_sub_distrib,← mul_sub] at p
  have q := dvd_sub p (dvd_mul_of_dvd_right (match_after tail _ g.wide) G.last)
  rw [add_sub_cancel_right] at q
  simp only [← mul_sub] at q
  rw [← sum_erase_add _ _ (mem_range.mpr g.wide),Nat.add_zero,Nat.add_zero] at q
  exact (dvd_add_right rest).mp q

theorem restore (h : Run F G a) (g : Rule G) (unit : G.c 0=1 ∨ G.c 0=2)
    (t : Tail a (z+1) 0) (tail : ∀ j > i, Good a j) (later : z < G.value a i) :
    3 ∣ a i+a (i+3) := by
  have q := beyond h.swap g t later
  have p := beyond h.swap g t (later.trans (g.ordered h.inc (show i < i+2 by omega)))
  have u := cancel_after g tail q p
  have v := (tail (i+2) (by omega)).2
  rw [show i+2+1=i+3 by omega] at v
  rcases unit with e|e <;> rw [e] at u <;> omega

end Greedy.Thirds
