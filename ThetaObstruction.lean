import NamesOnPaths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A pair of coordinates that no double cover can realize

Each arm of a theta has one direction for the two bits. The last
edge of each arm has both bits zero. One linear functional is constant
on the names along each arm. The sum of these three constants would
have to be both zero and one.
-/

namespace RailBridge.CycleClasses

open Finset Binary Paired

local notation "𝔽" => ZMod 2

variable {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r s : V} {U : Fin 3 → Finset E}

omit [Fintype V] in
theorem arm_ends (hc : (star g r).card = 3)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hr : ∀ i, (star g r ∩ U i).card = 1) :
    ∃ x : Fin 3 → E, Function.Injective x ∧ univ.image x = star g r ∧
      ∀ i, star g r ∩ U i = {x i} := by
  choose x hx using fun i => card_eq_one.mp (hr i)
  have hm i : x i ∈ star g r ∩ U i := by rw [hx]; simp
  have hi : Function.Injective x := by
    intro i j he
    refine by_contra fun hn => disjoint_left.mp (hd i j hn) (mem_inter.mp (hm i)).2 ?_
    exact he.symm ▸ (mem_inter.mp (hm j)).2
  refine ⟨x,hi,eq_of_subset_of_card_le ?_ ?_,hx⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (mem_inter.mp (hm i)).1
  rw [hc,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem product_bit (i : Fin 3) (x y a b : 𝔽)
    (h : x + a = if i = 0 then 0 else 1) (k : y + b = if i = 1 then 0 else 1) :
    x*y + a*b = (if i = 0 then x else if i = 1 then y else x+y) +
      (if i = 2 then 1 else 0) := by
  fin_cases i <;> revert x y a b <;> decide

/-- The contradiction holds for names in an arbitrary set and any two binary functions on them. -/
theorem theta_names_impossible
    (hc : ∀ v, (star g v).card = 3) (hne : r ≠ s)
    (hrs : Disjoint (star g r) (star g s))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hr : ∀ i, (star g r ∩ U i).card = 1) (hs : ∀ i, (star g s ∩ U i).card = 1)
    (he : ∀ i v, v ≠ r → v ≠ s → Even (star g v ∩ U i).card)
    {a b : E → A} (hab : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    (α β : A → 𝔽)
    (hx : ∀ i e, e ∈ U i → α (a e) + α (b e) = if i = 0 ∨ e ∈ star g s then 0 else 1)
    (hy : ∀ i e, e ∈ U i → β (a e) + β (b e) = if i = 1 ∨ e ∈ star g s then 0 else 1) :
    False := by
  obtain ⟨x,hi,hu,hu'⟩ := arm_ends (hc r) hd hr
  obtain ⟨y,_,hv,hv'⟩ := arm_ends (hc s) hd hs
  have mx i : x i ∈ star g r ∩ U i := by rw [hu']; simp
  have my i : y i ∈ star g s ∩ U i := by rw [hv']; simp
  let t (i : Fin 3) (z : A) := if i = 0 then α z else if i = 1 then β z else α z + β z
  have hz : ∀ u v : 𝔽, u + v = 0 → u = v := by decide
  have hs' (e) (hem : e ∈ star g s) : α (a e) = α (b e) ∧ β (a e) = β (b e) := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hv.symm ▸ hem : e ∈ univ.image y)
    have hj := (mem_inter.mp (my j)).2
    exact ⟨hz _ _ (by simpa [hem] using hx j _ hj),hz _ _ (by simpa [hem] using hy j _ hj)⟩
  have hs0 i :
      α (a (y i)) = α (a (y 0)) ∧ β (a (y i)) = β (a (y 0)) := by
    have he := (mem_inter.mp (my i)).1
    have h0 := (mem_inter.mp (my 0)).1
    exact ⟨names_at_vertex hab h (hc s) α (fun e hm => (hs' e hm).1) he h0,
      names_at_vertex hab h (hc s) β (fun e hm => (hs' e hm).2) he h0⟩
  have ht (i) : t i (a (x i)) = t i (a (y i)) := by
    apply names_on_arm hab h hc hne (hu' i) (hv' i) (he i)
    intro e hem
    have h1 := hx i e hem
    have h2 := hy i e hem
    fin_cases i
    · exact hz _ _ (by simpa using h1)
    · exact hz _ _ (by simpa using h2)
    change α (a e) + β (a e) = α (b e) + β (b e)
    have hsum : α (a e) + α (b e) = β (a e) + β (b e) := by rw [h1,h2]; simp
    exact (show ∀ x y c d : 𝔽, x+y = c+d → x+c = y+d by decide) _ _ _ _ hsum
  have hp i : α (a (x i)) * β (a (x i)) + α (b (x i)) * β (b (x i)) =
      t i (a (y i)) + if i = 2 then 1 else 0 := by
    rw [← ht]
    have hx' := (mem_inter.mp (mx i)).2
    have hn := disjoint_left.mp hrs (mem_inter.mp (mx i)).1
    exact product_bit i _ _ _ _ (by simpa [hn] using hx i _ hx') (by simpa [hn] using hy i _ hx')
  have hu0 := Turns.flow_stars.mp (h (fun z => α z * β z)) r
  rw [← hu,sum_image hi.injOn,Fin.sum_univ_three] at hu0
  simp only [hp] at hu0
  simp [t,(hs0 1).2,(hs0 2).1,(hs0 2).2,← add_assoc,CharTwo.add_self_eq_zero] at hu0

#print axioms theta_names_impossible

end RailBridge.CycleClasses
