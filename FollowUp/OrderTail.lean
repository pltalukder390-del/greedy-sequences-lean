module

public import FollowUp.MixedThreshold

/-!
# A long skipped interval forces contact with a distant earlier term
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

variable {F Q : Form} {a : ℕ → ℤ} {w m n M l : ℕ} {p H G : ℤ}

def recent (Q : Form) (a : ℕ → ℤ) (n l : ℕ) :=
  (Ioo (a n) (a (n+1))).filter fun x =>
    Q.trial a (n+1-Q.d) x ∈ (Icc l n).image a

theorem recent_card (Q : Form) (a : ℕ → ℤ) (bound : n≤l+M) :
    (recent Q a n l).card ≤ M+1 := by
  have inj := Q.trial_injective a (n+1-Q.d)
  have sub : ((recent Q a n l).image (Q.trial a (n+1-Q.d))) ⊆ (Icc l n).image a := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hv).2
  rw [← card_image_of_injective _ inj]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [Nat.card_Icc]
  omega

def length (w d m M : ℕ) : ℤ := w*(d*m+M+3)

/-- Among the last trials before a sufficiently large gap ends, one
must mark an earlier term with index strictly below l. -/
theorem distant (room : Room F w) (r : Run F Q a)
    (unit : Q.slope=1) (hp : 0<p) (low : ∀ j<Q.d, -p≤pref Q j)
    (cap : p^m * (p*(Q.d*G)) < (p+1)^m*H) (hh : 0<H)
    (past : ∀ j<n, diff a j≤G) (bound : n≤l+M)
    (long : H+length w Q.d m M≤diff a n) :
    ∃ k, k+Q.d=n+1 ∧ ∃ x, a (n+1)-length w Q.d m M≤x ∧
      ∃ j<l, Q.trial a k x=a j := by
  let L := length w Q.d m M
  let J := diff a n-L
  have hj : H≤J := by unfold J L; omega
  have stretch : p^m*(p*(Q.d*G)) < (p+1)^m*J :=
    cap.trans_le (mul_le_mul_of_nonneg_left hj (by positivity))
  let extra := fixed Q a n ∪ recent Q a n l
  have size : Q.d*m+extra.card<Q.d*m+M+3 := by
    have t : extra.card≤_ := card_union_le (fixed Q a n) (recent Q a n l)
    have := recent_card Q a bound
    have := fixed_card r n
    omega
  obtain ⟨x,lo,hi,ok,clear,avoid⟩ :=
    free_mark room r unit hp low past stretch (hh.trans_le hj) extra size
  have same : ↑(w*(Q.d*m+M+3))=L := by simp [L,length]
  have left : a n<x := by omega
  have right : x<a (n+1) := by unfold J diff at hi; omega
  by_contra! no
  refine right.not_ge (r.least _ _ left ok ?_)
  intro k eq
  refine ⟨fun j hj => clear j (by omega),
    no_fixed left right eq (fun t => avoid (mem_union_left _ t)),?_⟩
  intro j lj hit
  by_cases prev : j<l
  · exact no k eq x (by unfold J L diff at lo; omega) j prev hit
  apply avoid
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨left,right⟩,?_⟩
  rw [show n+1-Q.d=k by omega,hit]
  exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩

theorem needed (room : Room F w) (r : Run F Q a)
    (unit : Q.slope=1) (wide : 0<Q.d) (z : 0<Q.last)
    (hp : 0<p) (low : ∀ j<Q.d, -p≤pref Q j)
    (cap : p^m * (p*(Q.d*G)) < (p+1)^m*H) (hh : 0<H)
    (past : ∀ j<n, diff a j≤G) (bound : n≤l+M)
    (long : H+length w Q.d m M≤diff a n) :
    0<l ∧ ∃ k, k+Q.d=n+1 ∧
      Q.last*diff a n+(a n-a l) <
        loadSum Q a k (Q.d-1) + Q.last*length w Q.d m M := by
  obtain ⟨k,eq,x,near,j,hj,hit⟩ :=
    distant room r unit hp low cap hh past bound long
  have lt := r.inc hj
  have high := mul_le_mul_of_nonneg_left near z.le
  rw [trial unit wide eq] at hit
  exact ⟨by omega,k,eq,by unfold diff; linarith⟩

end Greedy.Mixed.Ordered
