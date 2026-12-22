import MenuColors

/-!
# The twelve rows for three specified marks

The distinguished vertex, its partner and a third vertex are on one side.
They have three possible marks each. Each integer contains twelve indices
of five bits each. The first index uses the five low bits.
-/
namespace Petersen.Blocks
open Finset RailBridge.Branch

def partner : Fin 8 → Fin 8 := ![1,2,0,0,5,6,4,4]

def third : Fin 8 → Fin 8 := ![3,3,3,1,7,7,7,5]

def left (i : Fin 8) : Bool := decide (i.val < 4)

private def choices : Fin 8 → List ℕ :=
  ![[0x618cc5186d11520,0x618d7cb46d12100,0xca8d7c98cd42138,0x2984c198d2620c4,
    0x298cc198cd618c4,0x824a93a4a511052,0x2a44c198c691064,0x2a4ad524a51084d,
    0x828ad024b2610ca,0x1a0ad024b2608d2,0x998b7824b2608c5],
   [0x6b0a471550d110a,0x1a88acb14061051,0x4a8a4ca56091508,0x5a8c842c6921448,
    0x1a8aa7251341451,0x698e8298a141044,0x9a4f2b1c7160050,0x698f541c737a0ca,
    0x698d5724d01088a,0x1a828b1d1158870,0x5a8ca71d1120808],
   [0x41924c98d052885,0x41894ba4cd7a4c2,0x42121c98c651028,0x14a96a4c659042,
    0x620ad2a4d0290d0,0x418d471c6151478,0x424e971c6929462,0x4249471c3252072,
    0x628ed298c951462,0x24aa40cb2b8878,0x608cd29ca150878],
   [0xba0a9c9872c1080,0xb00ad51872c9080,0xba0a9c94adc1152,0xc18d7d2506d2041,
    0xc24801a466c1061,0x62480c240dd8854,0xca0c1398d2c1538,0xb24b7ba512d2897,
    0xca0b7c24b2c2138],
   [0x22cb89986370846,0x218b6088e269063,0x718b30a46349cf5,0x398c599862b1047,
    0x398c262467310a7,0x72485798c3a9443,0x310863250e6a083,0xa108e624c3a2096,
    0x728a3590c3494ce,0xaa886594ce4a087,0xa10d0a94c3a1096],
   [0x9290fa98b418c55,0xa0cab11c95094d5,0xa28ae328cb09475,0x318a32192c1944e,
    0x128aea98cb81463,0x3a08e1246a494c7,0x8a0cba191688456,0x8a0efaa4aa88483,
    0xa8cb7a4cb31096,0x304ae895168a089,0x318ebaa4cb82089],
   [0x89cc6624d5188cb,0x21cd6620d6690cb,0x8a8e5120cc390d3,0x728655a4c8094cf,
    0x8a4c6924ca710cb,0xa98c69190b1906b,0xa0866050871459,0x918829850b9a06c,
    0x798a71246a1a08c,0x92885914436a099,0x12885984ab6a08f],
   [0x7a4d89991438855,0x7a806494640149a,0x724d8494b49a093,0xa98d8618b43907a,
    0x52098600a4a9493,0xa98d859ccf3947a,0xa98a509c75b10f3,0xaa89199cd5b08f3,
    0xaa8f6994cfa1c75]]

private def packed (t : Fin 8) (a b c : Fin 3) : ℕ :=
  let j := a.val * 3 + b.val
  let n := if t = 3 ∨ t = 7 then j else if j = 0 then c.val else j + 2
  (choices t).getD n 0

def selectRow (t : Fin 8) (a b c : Fin 3) (m : Menu) : Fin 28 :=
  ⟨((packed t a b c >>> (5 * (entry m).val)) % 32) % 28, Nat.mod_lt _ (by decide)⟩

def blockRows (t : Fin 8) (a b c : Fin 3) (m : Menu) : Link → Bool :=
  tone (code m (selectRow t a b c m))

def countPair (y : Menu → Link → Bool) (i : Fin 8) (j : Fin 3) : ℕ :=
  differences y (links i 0) (links i j.succ)

def required (t : Fin 8) (a b c : Fin 3) (i : Fin 8) (j : Fin 3) : Prop :=
  (i = t → j = a) ∧ (i = partner t → j = b) ∧ (i = third t → j = c)

def good (t : Fin 8) (a b c : Fin 3) : Prop :=
  let y := blockRows t a b c
  (∀ i j, countPair y i j ≤ 8 ∧ (required t a b c i j → countPair y i j = 8)) ∧
  (∀ m, y m (links t 0) = y m (links t a.succ) → ∀ k, y m (links t k) = y m (links t 0)) ∧
  ∀ i, left i ≠ left t → ∀ m z, ∃ k, y m (links i k) = z

set_option maxHeartbeats 3200000 in
theorem rows_good : ∀ (t : Fin 8) (a b c : Fin 3), good t a b c := by
  unfold good required
  decide +kernel

#print axioms rows_good
end Petersen.Blocks
