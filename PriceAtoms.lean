import PriceSplice
import PairPriceLaw

/-!
# Prices on two vertices

Each split has an edge of each color between the two vertices.
One of the splits has a nonpositive total price.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

theorem closed_prices_two (hn : Fintype.card V = 2) : ClosedPrices g := by
  obtain ⟨u,v,hu,hv⟩ := card_eq_two.mp (show (univ : Finset V).card = 2 from hn)
  have hV : ∀ i, i = u ∨ i = v := fun i => by
    have h := mem_univ i
    rw [hv,mem_insert,mem_singleton] at h
    exact h
  have hs (a) : star g a = star g u := by
    ext d
    rw [star_mem_two hu hV a,star_mem_two hu hV u]
  intro w hw C hC
  obtain ⟨e,he,he',A,hA,ha⟩ := hC u
  obtain ⟨B,hB,hb⟩ := (hC v).read he (he'.trans (hs v).symm)
  obtain ⟨i,hi,hi'⟩ : ∃ i : Fin 4, i ≠ 0 ∧ A i + B i ≤ 0 := by
    by_contra! h
    linarith only [hA.1,hB.1,h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  let x := Function.extend e (pattern i) (fun _ => false)
  have eq : x ∘ e = pattern i := funext fun j =>
    he.extend_apply (pattern i) (fun _ => false) j
  have hx : Parity g x := by
    intro a
    rw [hs a,← he',sum_image he.injOn]
    change Even (∑ j, ((x ∘ e) j).toNat)
    rw [eq]
    exact pattern_even _
  refine ⟨x,∅,hx,?_,?_⟩
  · intro b f hf p q
    have hi'' : ∀ s : Fin 4, s ≠ 0 → ∀ c, ∃ j, pattern s j = c := by decide
    obtain ⟨j,hj⟩ := hi'' i hi b
    have hm : x (e j) = b := (congrFun eq j).trans hj
    have h := hf (e j) (by simp [color,hm])
    have hmem (a) : e j ∈ star g a := by
      rw [hs a,← he']
      exact mem_image_of_mem e (mem_univ j)
    have hh : f u = f v := by
      rcases star_inter_ends hu (mem_inter.mpr ⟨hmem u,hmem v⟩) with ⟨h1,h2⟩|⟨h1,h2⟩
      · simpa [h1,h2] using h
      · simpa [h1,h2] using h.symm
    rcases hV p with rfl|rfl <;> rcases hV q with rfl|rfl <;> simp [hh]
  · rw [sum_empty,mul_zero,zero_add,hv,sum_pair hu,ha,hb x (hx v),eq,pattern_state]
    exact hi'.trans (sum_nonneg (fun d _ => hw d))

#print axioms closed_prices_two
end
end RailBridge.Paired

/-!
# Prices when a contraction creates loops

The star excludes loops. A repair can omit them.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem OpenPrices.loops {g : E → Option V × Option V}
    (h : OpenPrices (fun d : {e : E // (g e).1 ≠ (g e).2} => g d.val)) :
    OpenPrices g := by
  let D := {e : E // (g e).1 ≠ (g e).2}
  let G := fun d : D => g d.val
  have hv (v) : (star G v).image Subtype.val = star g v := star_trim_image v
  intro w hw C hC
  have hC' (v : V) : StarPrice (star G (some v)) (fun x => C v (extendEdges g x)) := by
    obtain ⟨e,he,hs,z,hz,heq⟩ := hC v
    have hd (i) : (g (e i)).1 ≠ (g (e i)).2 :=
      nonloop_of_mem_star (v := some v) (hs ▸ mem_image_of_mem e (mem_univ i))
    let a : Fin 4 → D := fun i => ⟨e i,hd i⟩
    refine ⟨a,fun i j hij => he (congrArg Subtype.val hij),?_,z,hz,?_⟩
    · apply (image_injective (f := Subtype.val) Subtype.val_injective)
      rw [image_image,hv]
      exact hs
    · intro x
      dsimp only
      rw [heq]
      refine congrArg (fun y => z (cutState y)) (funext fun i => ?_)
      simp [extendEdges,a,hd]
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
# A price test on simple atoms for the half-integral bound

A smallest shore needs a price bound for the four states at its root.
The complementary graph uses these prices at the contracted vertex.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
  [Fintype E] [DecidableEq E] {g : E → V × V}

/-- The hypothesis applies only to simple graphs without a proper cut of size four. -/
theorem prices_of_atoms {n : ℕ} (h : AtomicPrices n)
    (hn : Fintype.card V ≤ n) (hg : Quartic g) : ClosedPrices g := by
  induction n generalizing V with
  | zero => have := Fintype.card_pos (α := V); omega
  | succ n ih =>
    by_cases h2 : Fintype.card V = 2
    · exact closed_prices_two h2
    have := Fintype.one_lt_card (α := V)
    obtain ⟨S,hq,h6,hs,hle,ho,hlt⟩ := smallest_quartic_side hg (by omega)
    rw [Fintype.card_option,Fintype.card_coe] at hs
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
    apply ClosedPrices.splice ⟨r,hr⟩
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
      exact ih (fun G h4 hle => h G h4 (Nat.le_succ_of_le hle)) (by omega) ho

open FractionalCuts TSPRealTours in
/-- One tour distribution works for each symmetric metric on the same point. -/
theorem half_tours_of_prices {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (h : AtomicPrices (Fintype.card V)) (r : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ 4/3 * objective c x := by
  classical
  obtain ⟨B,_,G,hg,rfl⟩ := half_quartic hx hh
  have h0 : Parity G (fun _ => false) := fun v => by simp
  have hall : EvenState G univ := by simpa [color] using even_color h0 hg false
  suffices ht : ∀ w : B → ℝ, (∀ e, 0 ≤ w e) →
      ∃ s H : Finset B, EvenState G s ∧ Connected G (s ∪ H) ∧ Connected G (sᶜ ∪ H) ∧
        6 * (Fintype.card V : ℝ) * (∑ e ∈ H, w e) ≤
          ((Fintype.card V : ℝ) - 0) * ∑ e, w e by
    simpa using TwoPort.star_tours 0 r hall ht
  intro w hw
  obtain ⟨y,H,hy,hH,hc⟩ := prices_of_atoms h le_rfl hg w hw (fun _ _ => 0)
    (fun v => StarPrice.zero (hg.degree v))
  have heq : (color y true)ᶜ = color y false := by ext; simp [color]
  refine ⟨color y true,H,even_color hy hg true,hH _,by rw [heq]; exact hH _,?_⟩
  simp only [sum_const_zero,add_zero] at hc
  rw [sub_zero,mul_comm 6,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

#print axioms prices_of_atoms
#print axioms half_tours_of_prices
end
end RailBridge.Paired
