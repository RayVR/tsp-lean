import MenuTrace

/-!
# Two paths or two cycles in each piece

Each internal vertex has degree two in each color.
An active port has one edge of each color.
At each other port, an independent bit selects the two edges of that color.
For each color, all its incident vertices connect to internal vertex three.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.PairRank
noncomputable section

def ribbon (a s : Fin 3 → Bool) : ℕ :=
  if a 0 then
    if a 1 then
      if s 2 then 198838105432756292012270 else 45177848693933073585354
    else if s 1 then 229378455526926158317790 else 42696876457779573638860
  else if a 1 then
    if s 0 then 116012260588155225427037 else 40491803909218323711700
  else if s 0 then
    if s 1 then
      if s 2 then 40465351727596732466303 else 40454329598487212479579
    else if s 2 then 42678997027616638453357 else 42677200531101233604169
  else if s 1 then
    if s 2 then 40454329598487212376822 else 40474577342602939880146
  else if s 2 then 161013061213145722591972 else 45196367495596533438144

def stripeOK (a s : Fin 3 → Bool) (n : ℕ) : Prop :=
  traces n (.inr 3) ∧
  (∀ i : Fin 8, ∀ c : Bool,
      (∑ l ∈ star piece (.inr i), if tone n l = c then 1 else 0 : ℕ) = 2) ∧
  (∀ j : Fin 3, ∀ c : Bool,
      (∑ v, if tone n (.inl (j,v)) = c then 1 else 0 : ℕ) =
        if a j then 1 else if s j = c then 2 else 0)

set_option maxHeartbeats 1600000 in
theorem ribbon_ok (a s : Fin 3 → Bool) (ha : Even (∑ j, (a j).toNat)) :
    stripeOK a s (ribbon a s) := by
  have chk : ∀ u v w x y z : Bool, Even (u.toNat + v.toNat + w.toNat) →
      stripeOK ![u,v,w] ![x,y,z] (ribbon ![u,v,w] ![x,y,z]) := by
    unfold stripeOK traces meet
    decide +kernel
  have tab (f : Fin 3 → Bool) : f = ![f 0,f 1,f 2] := by
    funext j
    fin_cases j <;> rfl
  rw [tab a,tab s]
  rw [Fin.sum_univ_three] at ha
  exact chk _ _ _ _ _ _ ha

theorem stripeOK.constant {a s : Fin 3 → Bool} {n : ℕ} (h : stripeOK a s n)
    (c : Bool) (f : Point → Bool) (hf : Flat piece (color (tone n) c) f) (i : Fin 8) :
    f (.inr i) = f (.inr 3) := by
  apply h.1.paths c f hf
  by_contra! he
  have hi := h.2.1 i c
  rw [sum_eq_zero (fun l hl => if_neg (he l hl))] at hi
  contradiction

#print axioms ribbon_ok
#print axioms stripeOK.constant

end
end Petersen.Blocks
