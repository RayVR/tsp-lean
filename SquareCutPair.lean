import RailPoint

/-!
# Two classes of cycles at a cut

The two ends of each transition have equal color. Divide the sum by color.
A transition in each of two color classes gives four or more transitions in total.
-/

namespace RailBridge

open Finset RailMixture

variable {I : Type} [Fintype I]

private theorem two_class_cut (a : Equiv.Perm I) (g : I → Fin 3) (hg : ∀ i, g (a i) = g i)
    (f : I → Bool) {u v : I} (hu : f u ≠ f (a u)) (hv : f v ≠ f (a v)) (hd : g u ≠ g v) :
    4 ≤ ∑ i, if f i ≠ f (a i) then (1 : ℝ) else 0 := by
  let p := fun i => if g i = g u then f i else false
  let q := fun i => if g i = g u then false else f i
  have hp := transition_two a p ⟨u,by simpa [p,hg] using hu⟩
  have hq := transition_two a q ⟨v,by simpa [q,hg,hd.symm] using hv⟩
  have h := add_le_add hp hq
  rw [← sum_add_distrib, show (2:ℝ) + 2 = 4 by norm_num] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  by_cases hi : g i = g u <;> simp [p,q,hg,hi]

variable {V : Type} [Fintype V] [DecidableEq V]
    (a b : Equiv.Perm (V × Bool)) (hb : ∀ v j, b (v,j) = a (v,!j))

include hb in
theorem square_color_cut [Nonempty V]
    (g : V × Bool → Fin 3) (hg : ∀ i, g (a i) = g i)
    (hd : ∀ v, g (v,false) ≠ g (v,true))
    (W : Fin 3 → Finset V)
    (hw : ∀ t, ∀ f : V × Bool → Bool, (∀ i, f i = f (a i)) →
      (∀ v ∈ W t, f (v,false) = f (v,true)) → ∀ i j, f i = f j)
    (hu : ∀ v, ∃ t, v ∉ W t)
    (f : V × Bool → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ (∑ i, if f i ≠ f (a i) then (1 : ℝ) else 0) +
      ∑ i, if f i ≠ f (b i) then (1 : ℝ) else 0 := by
  by_cases ha : ∃ i, f i ≠ f (a i)
  · by_cases h : ∃ i, f i ≠ f (b i)
    · linarith only [transition_two a f ha, transition_two b f h]
    push_neg at h
    obtain ⟨⟨v,j⟩,hn⟩ := ha
    have he : f (v,!j) ≠ f (a (v,!j)) := by
      have hx : f (v,!j) = f (a (v,j)) := by simpa [hb] using h (v,!j)
      rw [hx,← hb,← h]
      exact hn.symm
    refine le_add_of_le_of_nonneg (two_class_cut a g hg f hn he ?_)
      (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
    cases j
    · exact hd v
    exact (hd v).symm
  push_neg at ha
  have hx (t) : ∃ v ∈ W t, f (v,false) ≠ f (v,true) := by
    by_contra! h
    obtain ⟨i,j,hn⟩ := hf
    exact hn (hw t f ha h i j)
  obtain ⟨u,_,hu'⟩ := hx 0
  obtain ⟨t,ht⟩ := hu u
  obtain ⟨v,hv,hv'⟩ := hx t
  have hne : u ≠ v := fun h => ht (h.symm ▸ hv)
  have hq (w j) : f (b (w,j)) = f (w,!j) := by rw [hb, ← ha]
  apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ({u,v} : Finset V))
    (fun _ _ _ => sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl))
  norm_num [hne,Fintype.sum_bool,hq,hu',hv',hu'.symm,hv'.symm]

#print axioms square_color_cut

end RailBridge
