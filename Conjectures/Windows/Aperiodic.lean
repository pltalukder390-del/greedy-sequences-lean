module

public import Conjectures.Windows.Frequencies
public import Mathlib.Data.Fintype.Pi

/-!
# Unique aperiodic final class implies a common column in a power

Two return lengths differing by one suffice. Their existence follows by
taking the least positive difference of return lengths. Finiteness is
used only for the uniform bound on the initial travel lengths.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Strip

variable {b H k l : ℕ} {S : Strip b} {x y : ℤ}

def Difference (S : Strip b) (H : ℕ) (y : ℤ) (d : ℕ) : Prop :=
  ∃ n, S.Path H y n y ∧ S.Path H y (n+d) y

theorem self (H : ℕ) (hy : S.dom y) : S.Path H y 0 y := by
  simpa [loc] using path_loc (r := 0) (k := 0) H hy (by simp)

theorem Difference.sub (hl : S.Difference H y l) (hk : S.Difference H y k)
    (e : S.Exact H) (h : k ≤ l) : S.Difference H y (l-k) := by
  obtain ⟨n,p,q⟩ := hl
  obtain ⟨m,r,s⟩ := hk
  refine ⟨_,p.concat e s,?_⟩
  rw [show n+(m+k)+(l-k) = n+l+m by omega]
  exact q.concat e r

theorem Difference.divides (hk : S.Difference H y k) (e : S.Exact H)
    (small : ∀ d < k, 0 < d → ¬ S.Difference H y d) (pos : 0 < k)
    (hl : S.Difference H y l) : k ∣ l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases h : l = 0
    · rw [h]; exact dvd_zero _
    have le : k ≤ l := le_of_not_gt fun lt => small l lt (by omega) hl
    have prev := ih (l-k) (by omega) (hl.sub hk e le)
    rw [← Nat.sub_add_cancel le]
    exact Nat.dvd_add prev (dvd_refl _)

def UniqueAperiodic (S : Strip b) (H : ℕ) : Prop :=
  ∃ y, S.dom y ∧ (∀ x, S.dom x → S.Reach H x y) ∧
    ∀ d : ℕ, S.DividesPeriod H y d → d = 1

theorem consecutive (e : S.Exact H) (hy : S.dom y)
    (all : ∀ x, S.dom x → S.Reach H x y)
    (trivial : ∀ d, S.DividesPeriod H y d → d = 1) : S.Difference H y 1 := by
  classical
  have pos : 0 < b^1 := by have := S.hb; simpa using (show 0 < b by omega)
  have first := path_loc H hy pos
  obtain ⟨t,ret⟩ := all _ first.2.1
  have diff (n : ℕ) (p : S.Path H y n y) : S.Difference H y n :=
    ⟨0,self H hy,by simpa⟩
  have ex : ∃ d, 0 < d ∧ S.Difference H y d :=
    ⟨1+t,by omega,diff _ (first.concat e ret)⟩
  obtain ⟨hp,hd⟩ := Nat.find_spec ex
  have eq := trivial (Nat.find ex) (fun j q => hd.divides e
    (fun d h pos hdiff => Nat.find_min ex h ⟨pos,hdiff⟩) hp (diff j q))
  rwa [eq] at hd

theorem Path.repeat (p : S.Path H y k y) (e : S.Exact H) (t : ℕ) :
    S.Path H y (t*k) y := by
  induction t with
  | zero => rw [zero_mul]; exact self H p.1
  | succ n ih =>
    rw [Nat.succ_mul]
    exact ih.concat e p

private theorem travel_bound (e : S.Exact H) (all : ∀ x, S.dom x → S.Reach H x y) :
    ∃ M, ∀ x, S.dom x → ∃ k ≤ M, S.Path H x k y := by
  classical
  let V := ↥(Finset.Icc (-(H:ℤ)) (H:ℤ)) → Bool
  let key : ℤ → V := fun x j => decide (S.bit (x+j.val))
  have ex (v : V) : ∃ k, ∀ x, S.dom x → key x = v → S.Path H x k y := by
    by_cases has : ∃ u, S.dom u ∧ key u = v
    · obtain ⟨u,hu,rfl⟩ := has
      obtain ⟨k,_,hy,r,hr,h⟩ := all u hu
      refine ⟨k,fun x hx eq => ⟨hx,hy,r,hr,?_⟩⟩
      have same : S.Same H x u := by
        intro j hj
        exact decide_eq_decide.mp (congrFun eq ⟨j,Finset.mem_Icc.mpr (abs_le.mp hj)⟩)
      exact (e.suffix hx hu same hr).trans h
    exact ⟨0,fun x hx eq => (has ⟨x,hx,eq⟩).elim⟩
  choose k hk using ex
  exact ⟨∑ v, k v,fun x hx => ⟨k (key x),
    Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _),hk _ x hx rfl⟩⟩

theorem mixing_of_aperiodic (e : S.Exact H) (g : S.UniqueAperiodic H) : S.Mixing H := by
  obtain ⟨y,hy,all,triv⟩ := g
  obtain ⟨n,p,q⟩ := consecutive e hy all triv
  obtain ⟨M,bound⟩ := travel_bound e all
  refine ⟨M*(n+1),y,hy,?_⟩
  intro x hx
  obtain ⟨k,hk,h⟩ := bound x hx
  rw [show M*(n+1) = k+k*n+(M-k)*(n+1) by
    rw [show k+k*n = k*(n+1) by ring,← add_mul,Nat.add_sub_of_le hk]]
  exact (h.concat e (p.repeat e k)).concat e (q.repeat e (M-k))

theorem aperiodic_of_mixing (e : S.Exact H) (mix : S.Mixing H) :
    S.UniqueAperiodic H := by
  obtain ⟨k,y,hy,g⟩ := mix
  refine ⟨y,hy,fun x hx => ⟨_,g x hx⟩,?_⟩
  intro d dvd
  have pos : 0 < b^1 := by have := S.hb; simpa using (show 0 < b by omega)
  have first := path_loc H hy pos
  have one := dvd _ (first.concat e (g _ first.2.1))
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_left (dvd _ (g y hy))).mpr one)

theorem aperiodic_core (e : S.Exact H) (m : ℕ) :
    S.UniqueAperiodic H ↔ (S.core m).UniqueAperiodic (H+m) := by
  rw [show S.UniqueAperiodic H ↔ S.Mixing H from
    ⟨mixing_of_aperiodic e,aperiodic_of_mixing e⟩,mixing_core e m]
  exact ⟨aperiodic_of_mixing (e.enlarge m),mixing_of_aperiodic (e.enlarge m)⟩

/-- All word lengths at once, under the original (small-window) hypothesis. -/
theorem word_frequencies (e : S.Exact H) (g : S.UniqueAperiodic H) {N : ℕ}
    (tails : ∀ z : ℤ, (N:ℤ) ≤ |z| → S.dom z) (w : List Bool) :
    UniformFrequency (S.markWord w) :=
  all_words e (mixing_of_aperiodic e g) tails w

end Greedy.Strip
