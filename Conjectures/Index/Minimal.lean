module

public import Conjectures.Index.State

/-!
# A minimal DFA with 89 states

The access table uses at most fourteen digits. Thirteen fixed test words,
including the empty suffix, distinguish all states. The function 'unpack'
is a proposed left inverse of the response code on the 89 states.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

def origin (s : State) : ℕ := (0x3a321d190e8d0e8c0746060103ee03a3030001f701d201d10180017b00fd00fc00fb00e900e800c100c000bf00be00bd00bc00a500a2007e007d00740073006b0060005f005e0059005600520051003f003e003d003c003b003a00390036003500310030002f002e002d002c002b002900280027001f001e001d001c001b001a001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000 >>> (16*s.val)) % 65536

def access (s : State) : List (Fin 2) :=
  ((List.range 14).reverse.map fun i => ⟨(origin s >>> i)%2,by omega⟩)

def probes : List (List (Fin 2)) :=
  [[0,0,0,0],
   [0,1,0,0,0,0],
   [1,0,0,0,0,0,0],
   [1,1,1,1,0,0,0],
   [0,0,1,0,0,0,0],
   [1,1,0,0,1,0,0],
   [1],
   [],
   [0,0,0,0,0,1,0],
   [0],
   [1,1],
   [0,0,0,1,1,0,1],
   [1,1,1,1,1,0]]

def response (s : State) : List (List (Fin 2)) → ℕ
  | [] => 0
  | w::ws => (if lit (machine.evalFrom s w) then 1 else 0) + 2*response s ws

def unpack (n : ℕ) : ℕ :=
  (0x700000000000000000000000000000000000000000000000000000000520000000000000000000000000000000010000000000000333e0013005400002e00000058000000000000000000000000000000000000000000000b00000000000000000000000000000000000000004500000000000000000000000018314a00000400001e000000000000001f000000000000000000000000000000000030000000000000000000000000001700000000000000000000392c000026000000350000000000005300000000000000000000000000000f1400473f00000000004d000000000000323c000000490042000000004e0000003400002d00000000000000000000003b000000000000000000000000000000000057001d004b480000000c2900000000000000003600004f000300000000000000000023000000002b000000004600000000000000000000000000000000000000000000270000000000090000000000000e152200000000000000000000000000000128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d000000000000565500000000000000000000000000000000000000080000000000000051020000000000004c00002100000038000000000000000000000d0000000000001b00002a00000000000000000019000000000000000000000000000000000000000025430000000000000500000000000006001100000000000000003a000a000012000000000000000000000000000000000000000000000000000000000000000000000000000000002f0000000000000000000000000000000000444100000000000000000000000000002400000000000000370000000000000000000000000000000000000000401600000000000000000000000000000000000000000000501a00000000000020001c000000 >>> (8*(n%698))) % 256

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem accessible : ∀ s : State, machine.eval (access s) = s := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem decode : ∀ s : State, unpack (response s probes) = s.val := by
  decide +kernel

theorem distinguish (s t : State) (hne : s ≠ t) :
    ∃ ds ∈ probes, ¬ (machine.evalFrom s ds ∈ machine.accept ↔
      machine.evalFrom t ds ∈ machine.accept) := by
  by_contra! same
  have eq (vs : List (List (Fin 2))) (hv : ∀ v ∈ vs, v ∈ probes) :
      response s vs = response t vs := by
    induction vs with
    | nil => rfl
    | cons w ws ih =>
      have he : lit (machine.evalFrom s w) = lit (machine.evalFrom t w) :=
        Bool.eq_iff_iff.mpr (same w (hv _ List.mem_cons_self))
      rw [response,response,he,ih (fun v h => hv v (List.mem_cons_of_mem _ h))]
  apply hne
  exact Fin.ext ((decode s).symm.trans ((congrArg unpack (eq probes (fun _ h => h))).trans (decode t)))

theorem minimal :
    (∀ s, ∃ ds, machine.eval ds = s) ∧
    ∀ s t, s ≠ t → ∃ ds, ¬ (machine.evalFrom s ds ∈ machine.accept ↔
      machine.evalFrom t ds ∈ machine.accept) := by
  refine ⟨fun s => ⟨_,accessible s⟩,fun s t h => ?_⟩
  obtain ⟨ds,_,good⟩ := distinguish s t h
  exact ⟨ds,good⟩

end Greedy.Index
