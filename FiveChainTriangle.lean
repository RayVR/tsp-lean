import TriangleGluing
import BlockTriangle

/-!
# Tour cost for five tight chains in two pairs

The three tight blocks `A ⊕ B`, `C ⊕ D`, and `E` contain five tight chains.
Each pair has an exact parity law from `two_leg_shore_law`.
The fifth chain `E` has a permutation law from `single_leg_law`.
The theorem `RailBridge.three_laws_four_thirds` connects these three laws and gives a tour at factor `4 / 3`.
-/

namespace TightChain

open Finset
open scoped BigOperators

noncomputable section

/-- Two disjoint tight pairs give four thirds for five tight chains. -/
theorem five_chains_two_pairs {A B C D E : Type}
    [Fintype A] [LinearOrder A] [OrderTop A]
    [Fintype B] [LinearOrder B] [OrderTop B]
    [Fintype C] [LinearOrder C] [OrderTop C]
    [Fintype D] [LinearOrder D] [OrderTop D]
    [Fintype E] [LinearOrder E] [OrderTop E]
    (r : (A ⊕ B) ⊕ (C ⊕ D) ⊕ E)
    {x : ((A ⊕ B) ⊕ (C ⊕ D) ⊕ E) → ((A ⊕ B) ⊕ (C ⊕ D) ⊕ E) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (htA : ∀ a : A, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : A => a ≤ t).image (fun t => Sum.inl (Sum.inl t))) = 2)
    (htB : ∀ b : B, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : B => b ≤ t).image (fun t => Sum.inl (Sum.inr t))) = 2)
    (htC : ∀ k : C, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : C => k ≤ t).image (fun t => Sum.inr (Sum.inl (Sum.inl t)))) = 2)
    (htD : ∀ d : D, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : D => d ≤ t).image (fun t => Sum.inr (Sum.inl (Sum.inr t)))) = 2)
    (htE : ∀ e : E, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : E => e ≤ t).image (fun t => Sum.inr (Sum.inr t))) = 2)
    (htAB : FractionalCuts.cutWeight x
      (Finset.univ.image (Sum.inl : A ⊕ B → (A ⊕ B) ⊕ (C ⊕ D) ⊕ E)) = 2)
    (htCD : FractionalCuts.cutWeight x
      (Finset.univ.image (fun t : C ⊕ D => Sum.inr (Sum.inl t))) = 2)
    {c : ((A ⊕ B) ⊕ (C ⊕ D) ⊕ E) → ((A ⊕ B) ⊕ (C ⊕ D) ⊕ E) → ℝ}
    (hsym : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  haveI : Nonempty (A ⊕ B) := ⟨Sum.inl ⊤⟩
  haveI : Nonempty (C ⊕ D) := ⟨Sum.inl ⊤⟩
  haveI : Nonempty E := ⟨⊤⟩
  let pCD : C ⊕ D → (A ⊕ B) ⊕ (C ⊕ D) ⊕ E := fun v => Sum.inr (Sum.inl v)
  let pE : E → (A ⊕ B) ⊕ (C ⊕ D) ⊕ E := fun t => Sum.inr (Sum.inr t)
  have hpCD : Function.Injective pCD := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  have hpE : Function.Injective pE := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  have htE_full : FractionalCuts.cutWeight x (Finset.univ.image pE) = 2 :=
    cutWeight_image_of_tight_suffix pE htE
  obtain ⟨hX1, hY1, hZ1⟩ :=
    block_triangle_cross_sums (A := A ⊕ B) (B := C ⊕ D) (C := E) hx htAB htCD htE_full
  let X : (A ⊕ B) → E → ℝ := fun u t => x (Sum.inl u) (Sum.inr (Sum.inr t))
  let Y : (A ⊕ B) → (C ⊕ D) → ℝ := fun u v => x (Sum.inl u) (Sum.inr (Sum.inl v))
  let Z : (C ⊕ D) → E → ℝ := fun v t => x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))
  have hX0 : ∀ u t, 0 ≤ X u t := fun u t => hx.nonneg _ _
  have hY0 : ∀ u v, 0 ≤ Y u v := fun u v => hx.nonneg _ _
  have hZ0 : ∀ v t, 0 ≤ Z v t := fun v t => hx.nonneg _ _
  obtain ⟨I, hI, p, gA, a₀, a₁, hp0, hp1, hgA_par, hgA_conn, ha_exp, ha_cost⟩ :=
    two_leg_shore_law hx (Sum.inl : A ⊕ B → (A ⊕ B) ⊕ (C ⊕ D) ⊕ E) Sum.inl_injective htA htB htAB
  obtain ⟨J, hJ, q, gB, b₀, b₁, hq0, hq1, hgB_par, hgB_conn, hb_exp, hb_cost⟩ :=
    two_leg_shore_law hx pCD hpCD htC htD htCD
  let lE : E → ℝ := fun t => ∑ u : A ⊕ B, X u t
  let rE : E → ℝ := fun t => ∑ v : C ⊕ D, Z v t
  have hlE0 : ∀ t, 0 ≤ lE t := fun t => sum_nonneg fun u _ => hx.nonneg _ _
  have hrE0 : ∀ t, 0 ≤ rE t := fun t => sum_nonneg fun v _ => hx.nonneg _ _
  have hlE1 : ∑ t : E, lE t = 1 := sum_comm.trans hX1
  have hrE1 : ∑ t : E, rE t = 1 := sum_comm.trans hZ1
  obtain ⟨s, hs0, hs1, hs_inc, hs_l, hs_r, hs_cost⟩ :=
    single_leg_law hx pE hpE htE lE rE hlE0 hrE0 hlE1 hrE1
      (block_triangle_row_C (A := A ⊕ B) (B := C ⊕ D) (C := E) hx)
  let gC : Equiv.Perm (Option E) → E → E × E := fun σ e => (e, legStep σ e)
  let z₀ : Equiv.Perm (Option E) → E := fun σ => (σ none).getD ⊤
  let z₁ : Equiv.Perm (Option E) → E := fun σ => (σ (some ⊤)).getD ⊤
  have hrowA : ∀ u : A ⊕ B,
      (∑ t : E, X u t) + (∑ v : C ⊕ D, Y u v) = RailBridge.expectedEndpoint p a₀ a₁ u :=
    fun u => (block_triangle_ext_A (A := A ⊕ B) (B := C ⊕ D) (C := E) x u).trans (ha_exp u).symm
  have hrowB : ∀ v : C ⊕ D,
      (∑ t : E, Z v t) + (∑ u : A ⊕ B, Y u v) = RailBridge.expectedEndpoint q b₀ b₁ v :=
    fun v => (block_triangle_ext_B (A := A ⊕ B) (B := C ⊕ D) (C := E) hx v).trans (hb_exp v).symm
  have hcolX : ∀ t : E, (∑ u : A ⊕ B, X u t) = ∑ k : Equiv.Perm (Option E), if z₀ k = t then s k else 0 :=
    fun t => (hs_l t).symm
  have hcolZ : ∀ t : E, (∑ v : C ⊕ D, Z v t) = ∑ k : Equiv.Perm (Option E), if z₁ k = t then s k else 0 :=
    fun t => (hs_r t).symm
  have hgC_conn : ∀ k, 0 < s k → ∀ f : E → Bool,
      (∀ e, f (gC k e).1 = f (gC k e).2) → ∀ u v, f u = f v :=
    fun σ hσ f hf => leg_connected σ (hs_inc σ hσ) f hf
  have hgC_par : ∀ k, 0 < s k → ∀ f : E → ZMod 2,
      (∑ e, (f (gC k e).1 + f (gC k e).2)) = f (z₀ k) + f (z₁ k) :=
    fun σ _ f => leg_parity σ f
  obtain ⟨l, hl_tour, hl_cost⟩ :=
    RailBridge.three_laws_four_thirds r c hsym h0 htri
      p gA a₀ a₁ q gB b₀ b₁ s gC z₀ z₁ X Y Z
      hp0 hp1 hq0 hq1 hs0 hs1 hX0 hX1 hY0 hY1 hZ0 hZ1
      hrowA hrowB hcolX hcolZ
      hgA_conn hgA_par hgB_conn hgB_par hgC_conn hgC_par
  have hcostA :
      (∑ i, p i * ∑ e, c (Sum.inl (gA i e).1) (Sum.inl (gA i e).2)) =
        FractionalCuts.objective
          (fun u₁ u₂ : A ⊕ B => c (Sum.inl u₁) (Sum.inl u₂))
          (fun u₁ u₂ : A ⊕ B => x (Sum.inl u₁) (Sum.inl u₂)) :=
    ha_cost (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂))
      (fun u₁ u₂ => hsym _ _) (fun u => h0 _)
  have hcostB :
      (∑ j, q j * ∑ e, c (Sum.inr (Sum.inl (gB j e).1)) (Sum.inr (Sum.inl (gB j e).2))) =
        FractionalCuts.objective
          (fun v₁ v₂ : C ⊕ D => c (Sum.inr (Sum.inl v₁)) (Sum.inr (Sum.inl v₂)))
          (fun v₁ v₂ : C ⊕ D => x (Sum.inr (Sum.inl v₁)) (Sum.inr (Sum.inl v₂))) :=
    hb_cost (fun v₁ v₂ => c (Sum.inr (Sum.inl v₁)) (Sum.inr (Sum.inl v₂)))
      (fun v₁ v₂ => hsym _ _) (fun v => h0 _)
  have hcostC :
      (∑ k, s k * ∑ e, c (Sum.inr (Sum.inr (gC k e).1)) (Sum.inr (Sum.inr (gC k e).2))) =
        FractionalCuts.objective
          (fun t₁ t₂ : E => c (Sum.inr (Sum.inr t₁)) (Sum.inr (Sum.inr t₂)))
          (fun t₁ t₂ : E => x (Sum.inr (Sum.inr t₁)) (Sum.inr (Sum.inr t₂))) :=
    hs_cost (fun t₁ t₂ => c (Sum.inr (Sum.inr t₁)) (Sum.inr (Sum.inr t₂)))
      (fun t₁ t₂ => hsym _ _) (fun t => h0 _)
  refine ⟨l, hl_tour, ?_⟩
  rw [block_triangle_objective (A := A ⊕ B) (B := C ⊕ D) (C := E) hsym hx]
  rw [hcostA, hcostB, hcostC] at hl_cost
  exact hl_cost

#print axioms five_chains_two_pairs

end

end TightChain
