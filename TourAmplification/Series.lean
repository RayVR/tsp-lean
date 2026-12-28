import TourAmplification.Bridge

/-!
# The loss from a disconnected copy does not increase in series
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section

variable {U V E F : Type} [Fintype E] [Fintype F]
    {g : E → U × U} {h : F → V × V} {s t : U} {u v : V}
    {x w : E → ℝ} {y z : F → ℝ} {d : ℕ} {L A B D M P Q : ℝ}

variable {m : E ⊕ F ⊕ Unit → ℕ} {p : ℕ}

theorem Ends.join (he : Ends (TourAmplification.join g h t u) m (.inl s) (.inr v) p) :
    Ends g (m ∘ Sum.inl) s t p ∧
    Ends h (fun e => m (.inr (.inl e))) u v p ∧ m (.inr (.inr ())) % 2 = p := by
  refine ⟨fun a => ?_,fun b => ?_,?_⟩
  · simpa only [crossing_join, crossing_const,Sum.elim_inl,Sum.elim_inr,ne_eq,
      not_true_eq_false, if_false, add_zero] using he (Sum.elim a (fun _ => a t))
  · simpa only [crossing_join,crossing_const,Sum.elim_inl,Sum.elim_inr,ne_eq,
      not_true_eq_false,if_false,zero_add,add_zero] using he (Sum.elim (fun _ => b u) b)
  · simpa [crossing_join,crossing_const] using he (Sum.elim (fun _ => false) (fun _ => true))

private theorem nc₁ {a : U → Bool} (ha : Nonconstant a) (b : V → Bool) :
    Nonconstant (Sum.elim a b) := by
  obtain ⟨i,j,hi⟩ := ha
  exact ⟨.inl i,.inl j,hi⟩

private theorem nc₂ (a : U → Bool) {b : V → Bool} (hb : Nonconstant b) :
    Nonconstant (Sum.elim a b) := by
  obtain ⟨i,j,hi⟩ := hb
  exact ⟨.inr i,.inr j,hi⟩

theorem Spans.join (hs : Spans (TourAmplification.join g h t u) m) :
    Spans g (m ∘ Sum.inl) ∧
    Spans h (fun e => m (.inr (.inl e))) ∧ 0 < m (.inr (.inr ())) := by
  refine ⟨fun a ha => ?_,fun b hb => ?_,?_⟩
  · simpa [crossing_join,crossing_const] using hs _ (nc₁ ha (fun _ => a t))
  · simpa [crossing_join,crossing_const] using hs _ (nc₂ (fun _ => b u) hb)
  · simpa [crossing_join,crossing_const] using
      hs (Sum.elim (fun _ => false) (fun _ => true)) ⟨.inl t,.inr u,by simp⟩

private theorem flip (g : E → U × U) (m : E → ℕ) (a : U → Bool) :
    crossing g m (fun i => !(a i)) = crossing g m a := by simp [crossing]

/-- At most one of the bridge and the two pieces can separate the ends. -/
theorem Reaches.join (hs : Reaches (TourAmplification.join g h t u) m (.inl s) (.inr v)) :
    Reaches g (m ∘ Sum.inl) s t ∧
    Reaches h (fun e => m (.inr (.inl e))) u v ∧
    (Spans g (m ∘ Sum.inl) ∨ Spans h (fun e => m (.inr (.inl e)))) ∧
    (m (.inr (.inr ())) = 0 →
      Spans g (m ∘ Sum.inl) ∧ Spans h (fun e => m (.inr (.inl e)))) := by
  have hg : Reaches g (m ∘ Sum.inl) s t := by
    intro f hf he
    simpa [crossing_join,crossing_const] using hs _ (nc₁ hf (fun _ => f t)) he
  have hh : Reaches h (fun e => m (.inr (.inl e))) u v := by
    intro f hf he
    simpa [crossing_join,crossing_const] using hs _ (nc₂ (fun _ => f u) hf) he
  refine ⟨hg,hh,?_,fun hz => ⟨fun a ha => ?_,fun b hb => ?_⟩⟩
  · by_contra! hn
    obtain ⟨hl,hr⟩ := hn
    obtain ⟨a,hca⟩ := not_forall.mp hl
    obtain ⟨ha,hca⟩ := _root_.not_imp.mp hca
    obtain ⟨b,hcb⟩ := not_forall.mp hr
    obtain ⟨hb,hcb⟩ := _root_.not_imp.mp hcb
    have hca := not_lt.mp hca
    have hcb := not_lt.mp hcb
    have hl : a s ≠ a t := fun he => not_le.mpr (hg a ha he) hca
    have hr : b u ≠ b v := fun he => not_le.mpr (hh b hb he) hcb
    by_cases he : a s = b v
    · have he' : a t = b u := by
        exact (show ∀ i j k l : Bool, i ≠ j → k ≠ l → i = l → j = k by decide) _ _ _ _ hl hr he
      have hc := hs _ (nc₁ ha b) he
      rw [crossing_join,if_neg (not_not.mpr he')] at hc
      omega
    have he' : a s = !(b v) := by
      exact (show ∀ i j : Bool, i ≠ j → i = !j by decide) _ _ he
    have he'' : a t = !(b u) := by
      exact (show ∀ i j k l : Bool, i ≠ j → k ≠ l → i ≠ l → j = !k by decide) _ _ _ _ hl hr he
    have hc := hs _ (nc₁ ha (fun i => !(b i))) he'
    rw [crossing_join,flip,if_neg (not_not.mpr he'')] at hc
    omega
  · simpa [crossing_join,crossing_const,hz] using hs _ (nc₁ ha (fun _ => a s)) rfl
  · simpa [crossing_join,crossing_const,hz] using hs _ (nc₂ (fun _ => b v) hb) rfl

theorem Segment.series (hg : Segment d g x w s t L A B D)
    (hh : Segment d h y z u v M P Q D) (hd : Even d) {C : ℝ} (hc : 0 ≤ C)
    (hb : 2*C ≤ D) :
    Segment d (join g h t u) (extend x y 1) (extend w z C) (.inl s) (.inr v)
      (L + M + C) (A + P + 2*C) (B + Q + C) D := by
  refine ⟨hg.toData.join hh.toData _ _ hd hc, by simp, hg.cuts_join hh, ?_,?_,?_⟩
  · intro m hs he
    obtain ⟨hl,hr,hm⟩ := hs.join
    obtain ⟨el,er,hp⟩ := he.join
    rw [join_price]
    have h2 : (2 : ℝ) ≤ (m (.inr (.inr ())) : ℝ) := by exact_mod_cast (show 2 ≤ m (.inr (.inr ())) from by omega)
    linarith only [hg.closed _ hl el, hh.closed _ hr er, mul_le_mul_of_nonneg_left h2 hc]
  · intro m hs he
    obtain ⟨hl,hr,hm⟩ := hs.join
    obtain ⟨el,er,_⟩ := he.join
    rw [join_price]
    have h1 : (1 : ℝ) ≤ (m (.inr (.inr ())) : ℝ) := by exact_mod_cast (show 1 ≤ m (.inr (.inr ())) from hm)
    linarith only [hg.path _ hl el, hh.path _ hr er, mul_le_mul_of_nonneg_left h1 hc]
  intro m hs he
  obtain ⟨hl,hr,hor,hm⟩ := hs.join
  obtain ⟨el,er,hp⟩ := he.join
  rw [join_price]
  by_cases hz : m (.inr (.inr ())) = 0
  · rw [hz, Nat.cast_zero, mul_zero]
    linarith only [hb, hg.closed _ (hm hz).1 el, hh.closed _ (hm hz).2 er]
  have h2 : (2 : ℝ) ≤ (m (.inr (.inr ())) : ℝ) := by
    exact_mod_cast (show 2 ≤ m (.inr (.inr ())) from by omega)
  rcases hor with hf|hf
  · linarith only [hg.closed _ hf el, hh.split _ hr er, mul_le_mul_of_nonneg_left h2 hc]
  · linarith only [hg.split _ hl el, hh.closed _ hf er, mul_le_mul_of_nonneg_left h2 hc]

#print axioms Segment.series

end
end TourAmplification
