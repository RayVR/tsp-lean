import CycleMixtures.Insertion
import CycleMixtures.Lengths

/-!
# The same ratio on graphs where every proper coloring fails the two cubic tests

The three modified edges need both colors of the chosen factor pair.
Their first three links retain these colors, so a second insertion is possible.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

open Paired PairRank Branch

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : E → Bool} {a b : ℝ}

private theorem reindex_parts {F : Type} [Fintype F] [DecidableEq F]
    (g : E → V × V) (x : E → Bool) (ρ : F ≃ E) (d : Bool) :
    clusters (g ∘ ρ) (color (x ∘ ρ) d) univ = clusters g (color x d) univ := by
  have he : paths (g ∘ ρ) (color (x ∘ ρ) d) univ = paths g (color x d) univ := by
    apply Setoid.ext
    intro v w
    constructor
    · intro h f hf
      apply h f
      rintro e he
      exact hf (ρ e) (by simpa [color,mem_inside] using he)
    intro h f hf
    apply h f
    intro e he
    obtain ⟨y,rfl⟩ := ρ.surjective e
    exact hf y (by simpa [color,mem_inside] using he)
  unfold clusters
  rw [he]

theorem Witness.reindex {F : Type} [Fintype F] [DecidableEq F]
    (ht : Witness g x a b) (ρ : F ≃ E) : Witness (g ∘ ρ) (x ∘ ρ) a b := by
  refine ⟨⟨?_,?_⟩,fun e => ht.loopless (ρ e),?_,ht.prob,ht.small,?_⟩
  · intro v
    have hv := ht.quartic.degree v
    rw [Paired.star,card_filter,← Equiv.sum_comp ρ] at hv
    simpa only [Paired.star,card_filter,Function.comp_apply] using hv
  · intro f hf
    have hc := ht.quartic.cuts f hf
    rw [boundary,← Equiv.sum_comp ρ] at hc
    exact hc
  · intro d q
    have he := ht.even d q
    rw [color,sum_filter,← Equiv.sum_comp ρ] at he
    simpa only [color,sum_filter,Function.comp_apply] using he
  obtain ⟨u,w,d,cap,hu,hw,hd,hcap,hf⟩ := ht.weights
  refine ⟨u,w,d,cap,?_,hw,?_,hcap,?_⟩
  · intro i
    rw [Covers,reindex_parts]
    exact hu i
  · intro i B
    refine ⟨(hd i B).1,fun A hs ha => (hd i B).2 A hs ?_⟩
    intro e he
    obtain ⟨f,rfl⟩ := ρ.surjective e
    exact ha f (by simpa [color] using he)
  intro S hn hne k hc
  refine hf S hn hne k ?_
  rw [card_border_boundary,boundary,← Equiv.sum_comp ρ]
  rw [card_border_boundary,boundary] at hc
  exact hc

variable {G : E ⊕ Fin 3 → V × V} {y : E ⊕ Fin 3 → Bool}

theorem Witness.series [Nonempty V] (ht : Witness G y a b)
    (hm : PathSubtour.Nonconstant (fun i => y (.inr i))) :
    (∀ c, Proper (PairRank.series G) c → ¬ WideTriples (PairRank.series G) c) ∧
      ∃ z, Witness (PairRank.series G) z a b := by
  obtain ⟨p,hp,_,hl⟩ := ht.insert_three hm
  have he : (fun i => (p ∘ again E) (.inr i)) = fun i => y (.inr i) :=
    funext fun i => hl i false
  obtain ⟨z,hz,_⟩ := (hp.reindex (again E)).insert_three (by rw [he]; exact hm)
  exact ⟨fun _ => series_no_wide,z,hz⟩

#print axioms Witness.series

open TSPRealTours FractionalCuts

/-- The initial factors need no proper four-coloring. The new graph has the
same bound even though every proper coloring fails a cubic cut test. -/
theorem series_tours [Nonempty V] (r : (V ⊕ Hub) ⊕ Hub)
    (hg : Quartic G) (hl : ∀ e, (G e).1 ≠ (G e).2)
    {L : ℝ} (hs : ShortSides G L) (hL : 3 ≤ L)
    (hy : EvenState G (color y false)) (hm : PathSubtour.Nonconstant (fun i => y (.inr i)))
    (hlen : ∀ d, ∀ A ∈ (clusters G (color y d) univ).parts, L ≤ (A.card : ℝ)) :
    (∀ c, Proper (series G) c → ¬ WideTriples (series G) c) ∧
    SubtourFeasible (graphPoint 4 (series G)) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List ((V ⊕ Hub) ⊕ Hub)),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : ((V ⊕ Hub) ⊕ Hub) → ((V ⊕ Hub) ⊕ Hub) → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (67*L-82)/(51*L-80) * objective c (graphPoint 4 (series G)) := by
  have ht := length_witness hg hl hs hL hy (s := L) (t := L) (by linarith)
    (by linarith) (by rw [← add_div]; norm_num) (hlen false) (hlen true)
  obtain ⟨hc,z,hz⟩ := ht.series hm
  have h := ratio_eq hL
  rw [h]
  letI : Nontrivial ((V ⊕ Hub) ⊕ Hub) :=
    ⟨⟨.inr (false,0),.inr (true,0),by simp⟩⟩
  exact ⟨hc,hz.tours r⟩

#print axioms series_tours

end
end RailBridge.CycleMixture
