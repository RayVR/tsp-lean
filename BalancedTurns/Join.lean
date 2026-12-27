import BalancedTurns.OpenShore
import BalancedTurns.Transfer

/-!
# Join two shores along a balanced cut

The two comparisons have the same frequency. Thus the lists can
agree on the four links in each sample. No internal edge must pay
for a missing color at the cut.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

open SixBlock

variable {S : Finset V} {c d e : E} {z : V → Bool}

omit [DecidableEq E] in
private theorem across_pin
    (hz : ∀ e, (g e).1 ≠ (g e).2 → z (g e).1 ≠ z (g e).2)
    (he : e ∈ border g S) : z (pin g S e) ≠ z (pin g Sᶜ e) := by
  have hn : (g e).1 ≠ (g e).2 := fun h => mem_border.mp he (by rw [h])
  by_cases hl : (g e).1 ∈ S
  · simpa [pin,hl] using hz e hn
  simpa [pin,hl] using (hz e hn).symm

theorem FourLinks.join (h : FourLinks g S a b c d) (h' : FourLinks g Sᶜ a b c d)
    (hg : Quartic g) (r : S) (s : ↥Sᶜ)
    (hz : ∀ e, (g e).1 ≠ (g e).2 → z (g e).1 ≠ z (g e).2)
    (ha : z (pin g S a) ≠ z (pin g S c)) (hb : z (pin g S b) ≠ z (pin g S d))
    (ht : GoodClosure g S r a b c d) (ht' : GoodClosure g Sᶜ s a b c d)
    (hx : ∀ v, (X ∩ star g v).card = 2)
    (hu : a ∈ X ↔ c ∈ X) (hv : b ∈ X ↔ d ∈ X) : FitsTurns g X g := by
  have h₁ : S ≠ univ := fun e => mem_compl.mp s.property (Finset.eq_univ_iff_forall.mp e s.val)
  have h₂ : Sᶜ ≠ univ := fun e => mem_compl.mp (Finset.eq_univ_iff_forall.mp e r.val) r.property
  have hl := side_quartic hg h₁ (by rw [links_at_root,h.size])
  have hr := side_quartic hg h₂ (by rw [links_at_root,h'.size])
  have hn (u v) (hi : u ∈ border g S) (hj : v ∈ border g S) (he : z (pin g S u) ≠ z (pin g S v)) :
      z (pin g Sᶜ u) ≠ z (pin g Sᶜ v) :=
    (show ∀ i j k l : Bool, i ≠ j → i ≠ k → j ≠ l → k ≠ l by decide) _ _ _ _ he
      (across_pin hz hi) (across_pin hz hj)
  obtain ⟨J,_,m,x,y,hx',hy,px,py,he,hs⟩ := PairOpening.align (h.quartic hg r ht.cuts)
    (h.opening hg hl r hz ha hb ht hx hu hv)
    (h'.opening hg hr s hz (hn a c (by simp [h.cut]) (by simp [h.cut]) ha)
      (hn b d (by simp [h.cut]) (by simp [h.cut]) hb) ht' hx hu hv)
  let l := fun j => x j ∘ linkName a b c d
  let t := fun j => y j ∘ linkName a b c d
  have eq (j) (i) (hi : i ∈ star (sideGraph g S) none) : l j i = t j i := by
    rw [links_at_root] at hi
    change x j (linkName a b c d i) = y j (linkName a b c d i)
    rcases h.on_cut hi with hi|hi
    · rw [hi,(he j).1]
    rw [hi,(he j).2]
  have hp : ∀ P, (∑ j, pairCost (sideGraph g Sᶜ) (t j) P) ≤ 199*m*P.card := by
    refine root_budget hr s (a := a) (b := b) (by simp [links_at_root,h'.cut])
      (by simp [links_at_root,h'.cut]) hy.size ?_ (h'.interior hr s py)
    obtain ⟨_,hac,had,hbc,hbd,_⟩ := h.ne
    simpa only [t,Function.comp_apply,linkName,if_neg hac,if_neg had,if_neg hbc,if_neg hbd] using hs
  let y' := paint g S l t
  have hc (w : V) : (∀ i, Even (∑ e ∈ star g w, (y' i e).toNat)) ∧
      ∀ u ∈ star g w, ∀ v ∈ star g w, u ≠ v →
        ∑ i, jump (y' i u) (y' i v) = (680 + 120 * jump (decide (u ∈ X)) (decide (v ∈ X))) * m := by
    by_cases hw : w ∈ S
    · exact h.turns r ⟨w,hw⟩ hu hv hx' (fun j => paint_left eq j ⟨w,hw⟩)
    exact h'.turns s ⟨w,mem_compl.mpr hw⟩ hu hv hy
      (fun j => paint_right (X := l) (Y := t) j ⟨w,mem_compl.mpr hw⟩)
  exact ⟨J,inferInstance,m,y',⟨hx'.pos,hx'.size,fun j v => (hc v).1 j,fun v => (hc v).2⟩,
    paint_budget hg hl hr r (h.interior hl r px) hp⟩

#print axioms FourLinks.join


end
end RailBridge.FactorSwap
