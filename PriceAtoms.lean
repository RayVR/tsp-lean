import PriceSplice
import PairPriceLaw

/-!
# Prices when a contraction creates loops

The star excludes loops. A repair can omit them.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem trim_order {g : E → V × V} {v : V} {r : Fin 4 → E}
    (hr : Function.Injective r) (hi : univ.image r = star g v) :
    let D := {e : E // (g e).1 ≠ (g e).2}
    ∃ p : Fin 4 → D, Function.Injective p ∧ univ.image p = star (fun d => g d.val) v ∧
      (∀ i, (p i).val = r i) ∧ ∀ x, extendEdges g x ∘ r = x ∘ p := by
  intro D
  have hd (i) : (g (r i)).1 ≠ (g (r i)).2 :=
    nonloop_of_mem_star (v := v) (hi ▸ mem_image_of_mem r (mem_univ i))
  let p : Fin 4 → D := fun i => ⟨r i,hd i⟩
  refine ⟨p,fun _ _ h => hr (congrArg Subtype.val h),?_,fun _ => rfl,fun x => ?_⟩
  · apply (image_injective (f := Subtype.val) Subtype.val_injective)
    rw [image_image,star_trim_image]
    exact hi
  funext i
  simp [extendEdges,p,hd]

omit [Fintype V] in
theorem StarPrice.trim {g : E → V × V} {v : V} {C : (E → Bool) → ℝ}
    (h : StarPrice (star g v) C) :
    StarPrice (star (fun d : {e : E // (g e).1 ≠ (g e).2} => g d.val) v)
      (fun x => C (extendEdges g x)) := by
  obtain ⟨e,he,hs,z,hz,heq⟩ := h
  obtain ⟨p,hp,hi,_,hc⟩ := trim_order he hs
  exact ⟨p,hp,hi,z,hz,fun x => by dsimp only; rw [heq,hc]⟩

theorem OpenPrices.loops {g : E → Option V × Option V}
    (h : OpenPrices (fun d : {e : E // (g e).1 ≠ (g e).2} => g d.val)) :
    OpenPrices g := by
  let D := {e : E // (g e).1 ≠ (g e).2}
  let G := fun d : D => g d.val
  have hv (v) : (star G v).image Subtype.val = star g v := star_trim_image v
  intro w hw C hC
  have hC' (v : V) : StarPrice (star G (some v)) (fun x => C v (extendEdges g x)) :=
    (hC v).trim
  obtain ⟨P,hP,hp⟩ := h (fun d => w d.val) (fun d => hw d.val)
    (fun v x => C v (extendEdges g x)) hC'
  refine ⟨fun y => P (y ∘ Subtype.val),?_,?_⟩
  · obtain ⟨e,he,hs,z,hz,heq⟩ := hP
    refine ⟨Subtype.val ∘ e,Subtype.val_injective.comp he,?_,z,hz,fun x => heq _⟩
    rw [← image_image,hs]
    exact hv _
  intro y hy
  rw [← hv,sum_image Subtype.val_injective.injOn] at hy
  obtain ⟨x,H,hx,he,hc,hcost⟩ := hp (y ∘ Subtype.val) hy
  refine ⟨extendEdges g x,H.image Subtype.val,parity_ext hx,?_,?_,?_⟩
  · intro d hd
    rw [← hv] at hd
    obtain ⟨e,hm,rfl⟩ := mem_image.mp hd
    simpa [extendEdges,e.property] using he e hm
  · intro r b f hf
    refine hc r b f ?_
    intro d hd
    apply hf d.val
    rcases mem_union.mp hd with hm|hm
    · exact mem_union_left _ (by simpa [extendEdges,color,d.property] using hm)
    · exact mem_union_right _ (mem_image_of_mem _ hm)
  · have hle := sum_le_sum_of_subset_of_nonneg
      (subset_univ ((univ : Finset D).image Subtype.val)) (f := w) (fun e _ _ => hw e)
    rw [sum_image Subtype.val_injective.injOn] at hle ⊢
    exact hcost.trans (add_le_add hle le_rfl)

#print axioms OpenPrices.loops
end
end RailBridge.Paired

/-!
# The price of a specified root is available as a reserve

Select a split with nonpositive total price at the root.
Each color has a root edge. The repair uses no edge at the root.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V}

omit [Fintype V] in
theorem attach_star {X H : Finset E} (h : Away g u (X ∪ H))
    {d : E} (hd : d ∈ star g u) (hx : d ∈ X) :
    Connected g (X ∪ (H \ star g u)) := by
  intro f hf i j
  have hc : ∀ p q, p ≠ u → q ≠ u → f p = f q := by
    apply h f
    intro e he h₁ h₂
    have hn : e ∉ star g u := by simp [star,h₁,h₂]
    exact hf e (by simpa [hn] using he)
  have ht := hf d (mem_union_left _ hx)
  obtain ⟨v,hv,he⟩ : ∃ v, v ≠ u ∧ f v = f u := by
    have he := (mem_filter.mp hd).2
    by_cases h1 : (g d).1 = u
    · exact ⟨_,(show (g d).2 ≠ u by intro h2; simp [h1,h2] at he),by rw [h1] at ht; exact ht.symm⟩
    · have h2 : (g d).2 = u := by by_contra h2; simp [h1,h2] at he
      exact ⟨_,h1,by rwa [h2] at ht⟩
  have ha (a : V) : f a = f u := by
    rcases eq_or_ne a u with rfl|hn
    · rfl
    exact (hc a v hn hv).trans he
  exact (ha i).trans (ha j).symm

/-- The estimate excludes the full star price from its right side. -/
theorem RootedPrices.reserve (hr : RootedPrices g u) (w : E → ℝ) (hw : ∀ d, 0 ≤ w d)
    (C : V → (E → Bool) → ℝ) (hC : ∀ v, StarPrice (star g v) (C v)) :
    ∃ x H, Parity g x ∧ (∀ b, Connected g (color x b ∪ H)) ∧
      Disjoint H (star g u) ∧
      6 * (∑ d ∈ H, w d) + (∑ v, C v x) + ∑ d ∈ star g u, w d ≤ ∑ d, w d := by
  let wo := fun e => if e ∈ star g u then 0 else w e
  let D := fun v => if v = u then (fun _ : E → Bool => (0:ℝ)) else C v
  have hD (v) : StarPrice (star g v) (D v) := by
    unfold D
    split
    · obtain ⟨e,he,hstar,_⟩ := hC v
      exact StarPrice.zero (by rw [← hstar,card_image_of_injective _ he]; simp)
    · exact hC v
  obtain ⟨P,⟨e,he,he',A,hA,ha⟩,hp⟩ := hr wo (fun d => by unfold wo; split <;> simp [hw]) D hD (by simp [D])
  obtain ⟨B,hB,hb⟩ := (hC u).read he he'
  obtain ⟨i,hi,hi'⟩ : ∃ i : Fin 4, i ≠ 0 ∧ A i + B i ≤ 0 := by
    by_contra hbad
    push_neg at hbad
    linarith only [hA.1,hB.1,hbad 1 (by decide),hbad 2 (by decide),hbad 3 (by decide)]
  let y := Function.extend e (pattern i) (fun _ => false)
  have eq : y ∘ e = pattern i := funext fun j => he.extend_apply (pattern i) (fun _ => false) j
  obtain ⟨x,H,hx,heq,hcon,hcost⟩ := hp y (by
    rw [← he',sum_image he.injOn]
    change Even (∑ j, ((y ∘ e) j).toNat)
    rw [eq]
    exact pattern_even _)
  have mem (j) : e j ∈ star g u := he' ▸ mem_image_of_mem e (mem_univ j)
  have ex : x ∘ e = pattern i := by
    funext j
    exact (heq _ (mem j)).trans (congrFun eq j)
  refine ⟨x,H \ star g u,hx,?_,sdiff_disjoint,?_⟩
  · intro b
    have hboth : ∀ s : Fin 4, s ≠ 0 → ∀ c, ∃ j, pattern s j = c := by decide
    obtain ⟨j,hj⟩ := hboth i hi b
    exact attach_star (hcon b) (mem j) (mem_filter.mpr
      ⟨mem_univ _,(congrFun ex j).trans hj⟩)
  have hW : (∑ d, wo d) + ∑ d ∈ star g u, w d = ∑ d, w d := by
    rw [star,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [wo,star,mem_filter,mem_univ,true_and]
    split <;> simp
  have hH : ∑ d ∈ H \ star g u, w d = ∑ d ∈ H, wo d := by
    rw [sdiff_eq_filter,sum_filter]
    exact sum_congr rfl fun e _ => by by_cases hs : e ∈ star g u <;> simp [wo,hs]
  have hV : (∑ v, D v x) + C u x = ∑ v, C v x := by
    rw [← sum_ite_eq' univ u (fun v => C v x) |>.trans (if_pos (mem_univ u)),← sum_add_distrib]
    exact sum_congr rfl fun v _ => by by_cases hv : v = u <;> simp [D,hv]
  rw [ha,eq,pattern_state] at hcost
  rw [hH,← hV,hb x (hx _),ex,pattern_state]
  linarith only [hW,hcost,hi']

#print axioms RootedPrices.reserve
end
end RailBridge.Paired

/-!
# A price test on simple atoms for the half-integral bound

The interior uses a price bound for the four states at its root.
The complementary graph uses these prices at the contracted vertex.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
  [Fintype E] [DecidableEq E] {g : E → V × V}

/-- The hypothesis applies only to simple graphs without a proper cut of size four. -/
theorem prices_of_atoms {n : ℕ} (h : AtomicPrices n)
    (hn : Fintype.card V ≤ n) (hg : Quartic g) (u : V) : RootedPrices g u := by
  induction n generalizing V with
  | zero => have := Fintype.card_pos (α := V); omega
  | succ n ih =>
    by_cases h2 : Fintype.card V = 2
    · exact rooted_pair u h2
    have := Fintype.one_lt_card (α := V)
    obtain ⟨S,hu,hq,h6,hs,hle,ho,hlt⟩ := root_smallest hg (by omega) u
    rw [Fintype.card_option,Fintype.card_coe] at hs
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
    apply RootedPrices.splice (S := S) ⟨r,hr⟩ ⟨u,mem_compl.mpr hu⟩
    · by_cases ht : S.card = 2
      · exact open_prices_two hq (by simpa using ht)
      have h4 : 4 ≤ Fintype.card (Option ↥S) := by
        rw [Fintype.card_option,Fintype.card_coe]; omega
      apply OpenPrices.loops
      have hh := trim_graph hq (h6.simple hq h4)
      refine h _ h4 (hle.trans hn) hh.1 (fun e => e.property) ?_
      intro T ha hb
      rw [boundary_trim]
      exact h6 T ha hb
    · haveI : Nontrivial (Option ↥(Sᶜ)) := by
        rw [← Fintype.one_lt_card_iff_nontrivial,Fintype.card_option,Fintype.card_coe,card_compl]
        rw [Fintype.card_option,Fintype.card_coe] at hle
        omega
      exact ih (fun G h4 hle => h G h4 (Nat.le_succ_of_le hle)) (by omega) ho _

open FractionalCuts TSPRealTours in
/-- Root prices give one tour distribution for each symmetric metric. -/
theorem half_tours_of_rooted_prices (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : ∀ u, RootedPrices g u) (r : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - 2 / (3 * (Fintype.card V : ℝ))) *
          objective c (graphPoint 4 g) := by
  classical
  have h0 : Parity g (fun _ => false) := fun v => by simp
  have hall : EvenState g univ := by simpa [color] using even_color h0 hg false
  apply TwoPort.star_tours 2 r hall
  intro w hw
  obtain ⟨u,hu⟩ := TwoPort.select_star hl w
  obtain ⟨y,H,hy,hH,_,hc⟩ := (hp u).reserve w hw (fun _ _ => 0)
    (fun v => StarPrice.zero (hg.degree v))
  have heq : (color y true)ᶜ = color y false := by ext; simp [color]
  refine ⟨color y true,H,even_color hy hg true,hH _,by rw [heq]; exact hH _,?_⟩
  simp only [sum_const_zero,add_zero,star,sum_filter] at hc
  linarith only [mul_le_mul_of_nonneg_left hc
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V)),hu]

open FractionalCuts TSPRealTours in
/-- One tour distribution works for each symmetric metric on the same point. -/
theorem half_tours_of_prices {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (h : AtomicPrices (Fintype.card V)) (r : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - 2 / (3 * (Fintype.card V : ℝ))) * objective c x := by
  classical
  obtain ⟨B,_,G,hg,hl,rfl⟩ := half_quartic hx hh
  exact half_tours_of_rooted_prices hg hl (fun u => prices_of_atoms h le_rfl hg u) r

#print axioms prices_of_atoms
#print axioms half_tours_of_rooted_prices
#print axioms half_tours_of_prices
end
end RailBridge.Paired
