import TurnTargets
import SplitCost

/-!
# One cut for the comparison and the repair budget

Select a row from a distribution that meets the edge budget.
Keep the initial price for each vertex or transfer budget between
vertices. If separation still costs too much, each choice of flows
has a cut with an inconsistent value.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Nonempty W] [Fintype I]
    {g : E → V × V} {G : E → W × W} {u : V} {r : Fin 4 → E} {s : Fin 4}
    {C : V → (E → Bool) → ℝ} {w : E → ℝ} {e f : E} {γ δ d : ℝ}
    {q : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

/-- The same set of rows works for all orders, all splits and all
allocations of the budget. A cut can use different labels at different
vertices. Each label uses only edges above its own price for a change. -/
theorem TestFloor.split_cut
    (h : TestFloor g u r s w (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y e) (y f))) δ)
    (hall : Connected G univ) (ha : ∀ F, Connected G F → Away g u F)
    (hr : univ.image r = star g u) (b : AffordableTest g u r s q x H)
    (hγ : 0 < γ) (hd : 0 < d) (hc : (∑ i, q i * ∑ v, C v (x i)) + d ≤ δ) :
    ∃ M : Finset I, γ ≤ (3 * γ - d) * (∑ i ∈ M, q i) ∧ 1/3 < ∑ i ∈ M, q i ∧
      ∀ i ∈ M, x i e = x i f ∧
      ∀ (P : PairCharges g u C) (m : V → Fin 3) (B : Finset V) (U : Finset E), e ∉ U →
        (Disjoint U (star g u) ∨
          (u ∉ B ∧ P.d u = r ∧ s = (m u).succ ∧ cutState (x i ∘ r) ≠ 0 ∧
            cutState (x i ∘ r) ≠ s)) →
      ∀ t : V → ℝ, (∀ v, (f ∈ star g v → star g v ⊆ U) → 0 ≤ t v) →
        (∀ v j, v ∈ B ∨ j = m v →
          3 * (∑ l : Fin 3, if l = j then 0 else
            if x i (P.d v 0) = x i (P.d v l.succ) then -P.a v l else P.a v l) ≤ t v) →
      ∀ k : W → ℕ, Function.Injective k →
      ∀ a : W → ℝ, (∀ v, 0 ≤ a v) →
        6 * (∑ v, a v) + (∑ v, t v) ≤ 6 * (∑ j ∈ H i, w j) + d →
      ∀ D : W → E → 𝔽, (∀ v, Binary.Flow G (D v)) →
      ∃ (z : V × Bool → 𝔽) (p : W → W → 𝔽) (l : 𝔽),
        (∀ v, (¬ (∃ u, k u < k v) → p v = 0) ∧ (∀ u, k u < k v → p v u = 0) ∧
          ∀ j, w j ≤ a v → Binary.diff G (p v) j = 0) ∧
        (∀ j ∈ U, (if j = f then l else 0) + (∑ v, D v j * Binary.diff G (p v) j) =
          Binary.diff (P.split m B) z j) ∧
        l + (∑ v, (p v v - ∑ j, (if x i j then D v j else 0) * Binary.diff G (p v) j)) ≠ 0 := by
  classical
  obtain ⟨M,hm,hq,hM⟩ := h.costly_separation b hγ hd hc
  refine ⟨M,hm,hq,fun i hi => ⟨(hM i hi).1,?_⟩⟩
  intro P m B U he hu t ht hb k hk a h₀ ha' D hD
  apply Classical.byContradiction
  intro hn
  obtain ⟨Y,hY,hy,hf,F,hF,hw⟩ :=
    (change_budget_iff hall h.nonneg hk (P.split m B) U f (x i) (∑ v, a v)).mpr
      ⟨a,D,h₀,le_rfl,hD,fun z p hp l hl =>
        by_contra fun hne => hn ⟨z,p,l,hp,hl,hne⟩⟩
  have hs := P.split_root hy hY hr hu
  have hprice := P.split_cost (b.even i) hy hY hf ht hb
  have he' : e ∉ Y := fun h' => he (hY h')
  have hlow := (hM i hi).2 _ F ((b.even i).xor (P.split_even hy).2.1)
    (fun k => ha _ (hF k)) hs (by simp [he',hf,(hM i hi).1])
  dsimp only at hlow hprice
  linarith only [hw,hlow,hprice,ha']

#print axioms TestFloor.split_cut
end
end RailBridge.Paired
