import MarkedMatchings
import PetersenSplits
import PetersenFeasible
import PetersenRestored

/-!
# A parity restriction on graphs with six edges on each proper cut

The vertices of the line graph are the Petersen edges.
Use the two incidences in the first triangle as the marked pair.
A uniform list of three samples fails even without the rank condition.
-/
namespace Petersen

open Finset FractionalCuts RailBridge RailBridge.Paired RailBridge.Subdivision

/-- Each nontrivial partition of the Petersen vertices into two sets cuts three or more edges. -/
theorem end_cut (z : City → Bool) (hn : PathSubtour.Nonconstant z) :
    3 ≤ (univ.filter fun i : Edge => z (edgeEnd (i,false)) ≠ z (edgeEnd (i,true))).card := by
  let S := univ.filter fun i => z i = true
  have hs (i) : i ∈ S ↔ z i = true := by simp [S]
  obtain ⟨a,b,hab⟩ := hn
  have hne : S.Nonempty := by
    cases ha : z a
    · exact ⟨b,(hs b).mpr (by cases hb : z b <;> simp_all only [ne_eq,not_true_eq_false])⟩
    exact ⟨a,(hs a).mpr ha⟩
  have hp : S ≠ univ := by
    intro h
    exact hab (((hs a).mp (h.symm ▸ mem_univ _)).trans ((hs b).mp (h.symm ▸ mem_univ _)).symm)
  let X := (S ×ˢ Sᶜ).filter fun t => adj t.1 t.2 = true
  have hx : 3 ≤ X.card := by
    have he : cutWeight point S = (X.card : ℝ) * (2/3) := by
      rw [cutWeight,crossWeight,← sum_product']
      simp only [point,← sum_filter,X,sum_const,nsmul_eq_mul]
    have hb := feasible.subtour S hne hp
    rw [he] at hb
    exact_mod_cast (show (3:ℝ) ≤ X.card by linarith)
  let Y := univ.filter fun i : Edge => z (edgeEnd (i,false)) ≠ z (edgeEnd (i,true))
  let d := fun i => if edgeEnd (i,false) ∈ S then (edgeEnd (i,false),edgeEnd (i,true))
    else (edgeEnd (i,true),edgeEnd (i,false))
  have hcov : ∀ u v : City, adj u v = true → ∃ i : Edge,
      (edgeEnd (i,false) = u ∧ edgeEnd (i,true) = v) ∨
      (edgeEnd (i,false) = v ∧ edgeEnd (i,true) = u) := by decide +kernel
  have hu : X ⊆ Y.image d := by
    rintro ⟨u,v⟩ huv
    obtain ⟨hUV,hadj⟩ := mem_filter.mp huv
    obtain ⟨hU,hV⟩ := mem_product.mp hUV
    have hz : z u ≠ z v := by
      intro h
      exact mem_compl.mp hV ((hs _).mpr (h ▸ (hs _).mp hU))
    obtain ⟨i,⟨hi,hj⟩|⟨hi,hj⟩⟩ := hcov u v hadj
    · exact mem_image.mpr ⟨i,by simp [Y,hi,hj,hz],by simp [d,hi,hj,hU]⟩
    · exact mem_image.mpr ⟨i,by simp [Y,hi,hj,hz.symm],by simp [d,hi,hj,mem_compl.mp hV]⟩
  exact hx.trans ((card_le_card hu).trans card_image_le)

theorem rotor_six : SixCuts (fun a : Port => (a.1,(rotor a).1)) := by
  refine six_of_triangles rotor_three ?_
  intro f hf hn
  have ha : ∀ v : City, ∃ p : Port, edgeEnd p = v := by decide +kernel
  choose u hu using ha
  have he : ∀ p q : Port, edgeEnd q = edgeEnd p → q = p ∨ q = rotor p ∨ q = rotor (rotor p) :=
    by decide +kernel
  have hx (p : Port) : f (u (edgeEnd p)) = f p := by
    rcases he p _ (hu (edgeEnd p)) with h|h|h <;> rw [h] <;> simp only [hf]
  obtain ⟨p,q,hpq⟩ := hn
  have hn' : PathSubtour.Nonconstant (f ∘ u) :=
    ⟨edgeEnd p,edgeEnd q,by simpa only [Function.comp_apply,hx] using hpq⟩
  simpa only [Function.comp_apply,hx] using end_cut (f ∘ u) hn'

/-- Use a list of 3k samples. If each mark has different colors in 2k or more samples, k must be even. -/
theorem even_marked_count {k : ℕ} (x : Fin (3*k) → Port → Bool)
    (he : ∀ i, Parity (fun a => (a.1,(rotor a).1)) (x i))
    (hm : ∀ v, 2*k ≤ (univ.filter fun i => x i (v,false) ≠ x i (rotor.symm (v,false))).card) :
    Even k :=
  cover_even (cover_of_colors rotor_ne rotor_three x he hm)

#print axioms rotor_six
#print axioms even_marked_count

end Petersen

/-!
# Six necessary classes with real weights

Each two different Petersen matchings have one common edge.
The mean intersection size with a fixed matching is five thirds.
Thus the total probability of each matching is one sixth.
-/

namespace Petersen

open Finset RailBridge RailBridge.Paired RailBridge.Subdivision

theorem factor_masses {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {x : Ω → Port → Bool}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : ∀ i, Parity (fun a => (a.1,(rotor a).1)) (x i))
    (hm : ∀ v, 2/3 ≤ sep p x (v,false) (rotor.symm (v,false))) (j : Fin 6) :
    (∑ i, if equalMarks rotor (x i) = sixFactors j then p i else 0) = 1/6 := by
  have hi : ∀ a b : Fin 6, (sixFactors a ∩ sixFactors b).card =
      if sixFactors a = sixFactors b then 5 else 1 := by decide +kernel
  have hc : ∀ a : Fin 6, (sixFactors a).card = 5 := by decide +kernel
  obtain ⟨hD,hfreq⟩ := matching_of_colors rotor_ne rotor_three hp hs he hm
  let D := fun i => equalMarks rotor (x i)
  have hu (i : Ω) : (∑ e ∈ sixFactors j, if e ∈ D i then p i else 0) =
      p i + 4 * (if D i = sixFactors j then p i else 0) := by
    rcases (hp i).eq_or_lt with hi0|hi0
    · simp [← hi0]
    obtain ⟨a,ha⟩ := factor_eq_six ((matching_iff_factor (D i)).mp (hD i hi0))
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul,ha,hi]
    split <;> push_cast <;> ring
  have ht := sum_congr (s₁ := univ) rfl (fun i _ => hu i)
  rw [sum_comm,sum_add_distrib,hs,← mul_sum] at ht
  have hv (e) : (∑ i, if e ∈ D i then p i else 0) = 1/3 := hfreq e
  simp_rw [hv] at ht
  rw [sum_const,nsmul_eq_mul,hc] at ht
  push_cast at ht
  unfold D at ht
  linarith

/-- For arbitrary weights there are six or more positive rows. -/
theorem six_positive {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {x : Ω → Port → Bool}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : ∀ i, Parity (fun a => (a.1,(rotor a).1)) (x i))
    (hm : ∀ v, 2/3 ≤ sep p x (v,false) (rotor.symm (v,false))) :
    6 ≤ (univ.filter fun i => 0 < p i).card := by
  classical
  have ht : ∀ j, ∃ i, 0 < p i ∧ equalMarks rotor (x i) = sixFactors j := by
    intro j
    by_contra! h
    have hv := factor_masses hp hs he hm j
    have hz (i) : (if equalMarks rotor (x i) = sixFactors j then p i else 0) = 0 := by
      rcases (hp i).eq_or_lt with hi|hi
      · simp [← hi]
      simp [h i hi]
    simp_rw [hz,sum_const_zero] at hv
    norm_num at hv
  choose f hf hx using ht
  have hi : Function.Injective sixFactors := by unfold Function.Injective; decide +kernel
  have hin : Function.Injective f := fun a b h => hi (by rw [← hx a,← hx b,h])
  have hle := card_le_card (show univ.image f ⊆ univ.filter fun i => 0 < p i from by
    intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,hf _⟩)
  simpa [card_image_of_injective _ hin] using hle

#print axioms factor_masses
#print axioms six_positive

end Petersen
