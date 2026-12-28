module

public import Conjectures.Hidden.State

/-!
# All fifteen states are reachable and pairwise distinguishable

Three digits suffice for reachability; a suffix of length two suffices
for every pair. The proof allows arbitrary leading zeros.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Hidden

def origin (m : State) : ℕ :=
  [0,1,3,4,16,17,18,19,20,21,23,81,82,105,106][m.val]?.getD 0

def letter (n : ℕ) : Fin 5 := ⟨n%5,by omega⟩

def access (m : State) : List (Fin 5) :=
  [letter (origin m/25),letter (origin m/5),letter (origin m)]

theorem reachable : ∀ m, machine.eval (access m) = m := by decide +kernel

def separate (s t : State) : Bool :=
  (List.finRange 5).any (fun i => (List.finRange 5).any (fun j =>
    lit (go (go s i.val) j.val) != lit (go (go t i.val) j.val)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem separation : ∀ s t, s ≠ t → separate s t = true := by
  have check : (List.finRange 15).all (fun s => (List.finRange 15).all
      (fun t => s == t || separate s t)) = true := by decide +kernel
  intro s t hn
  have eq := List.all_eq_true.mp (List.all_eq_true.mp check s (by simp)) t (by simp)
  simpa [hn] using eq

def Minimal : Prop :=
  (∀ s, ∃ ds, machine.eval ds = s) ∧
  ∀ s t, s ≠ t → ∃ ds, ¬ (machine.evalFrom s ds ∈ machine.accept ↔
    machine.evalFrom t ds ∈ machine.accept)

theorem minimal : Minimal := by
  refine ⟨fun s => ⟨_,reachable s⟩,?_⟩
  intro s t hn
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (separation s t hn)
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hi
  refine ⟨[i,j],?_⟩
  change ¬ (lit (go (go s i.val) j.val) = true ↔ lit (go (go t i.val) j.val) = true)
  exact fun he => (bne_iff_ne.mp hj) (Bool.eq_iff_iff.mpr he)

end Greedy.Hidden
