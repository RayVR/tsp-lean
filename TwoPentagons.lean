import CapPairTours
import TwoCycleFlow
import RailNecessaryCut

/-!
# Two pentagons from a permutation

If each orbit has size three or five, ten ports outside triangles
give two disjoint five-letter words. No order on the paths is required.
-/

namespace RailBridge.CapWord
open Finset Subdivision RailMixture FractionalCuts TSPRealTours
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {R : Equiv.Perm (E × Bool)}

private def five (R : Equiv.Perm (E × Bool)) (p : E × Bool) :
    Word (Fin 5) (E × Bool) where
  pos i := (R ^ i.val) p
  next := finRotate 5
  cyclic := by
    intro f hf i j
    have h (a : Fin 5) : f 0 = f a := by
      induction a using Fin.induction with
      | zero => rfl
      | succ a ha =>
        have hi := hf a.castSucc
        rw [finRotate_succ_apply, Fin.coeSucc_eq_succ] at hi
        exact ha.trans hi
    exact (h i).symm.trans (h j)

omit [Fintype E] [DecidableEq E] in
private theorem step {p : E × Bool} (hp : (R ^ 5) p = p) (i : Fin 5) :
    (five R p).pos (i + 1) = R ((five R p).pos i) := by
  fin_cases i <;> first | rfl | exact hp.symm

omit [Fintype E] [DecidableEq E] in
private theorem no_two (hR : ∀ p, p.1 ≠ (R p).1)
    (hc : ∀ p, R (R (R p)) = p ∨ (R ^ 5) p = p) (p) : R (R p) ≠ p := by
  intro he
  apply hR p
  apply congrArg Prod.fst
  rcases hc p with h | h
  · rw [he] at h
    exact h.symm
  change R (R (R (R (R p)))) = p at h
  rw [he,he] at h
  exact h.symm

omit [Fintype E] [DecidableEq E] in
private theorem distinct (hR : ∀ p, p.1 ≠ (R p).1)
    (h2 : ∀ p, R (R p) ≠ p) {p : E × Bool} (hp : (R ^ 5) p = p) :
    Function.Injective (five R p).pos := by
  have h₁ (i : Fin 5) : (five R p).pos i ≠ (five R p).pos (i+1) := by
    rw [step hp]
    exact fun e => hR _ (congrArg Prod.fst e)
  have h₂ (i : Fin 5) : (five R p).pos (i+1+1) ≠ (five R p).pos i := by
    rw [step hp,step hp]
    exact h2 _
  intro i j he
  rcases (show ∀ i j : Fin 5, i = j ∨ j = i+1 ∨ i = j+1 ∨ j = i+1+1 ∨ i = j+1+1
      by decide) i j with h | rfl | rfl | rfl | rfl
  · exact h
  · exact (h₁ _ he).elim
  · exact (h₁ _ he.symm).elim
  · exact (h₂ _ he.symm).elim
  exact (h₂ _ he).elim

omit [Fintype E] [DecidableEq E] in
private theorem stable_member {p : E × Bool} (hp : (R ^ 5) p = p)
    {S : Finset (E × Bool)} (hs : ∀ a, R a ∈ S → a ∈ S)
    (hn : p ∉ S) (i : Fin 5) : (five R p).pos i ∉ S := by
  induction i using Fin.induction with
  | zero => exact hn
  | succ i hi =>
    rw [← Fin.coeSucc_eq_succ,step hp]
    exact fun h => hi (hs _ h)

private theorem five_pair (hR : ∀ p, p.1 ≠ (R p).1)
    (hc : ∀ p, R (R (R p)) = p ∨ (R ^ 5) p = p)
    (hn : ((trianglePorts R)ᶜ).card = 10) :
    ∃ U W : Word (Fin 5) (E × Bool), Pair R U W := by
  let S := (trianglePorts R)ᶜ
  have hs : S.card = 10 := hn
  have h₂ := no_two hR hc
  have hfive (p) (hp : p ∈ S) : (R ^ 5) p = p :=
    (hc p).resolve_left (fun he => (mem_compl.mp hp) (mem_filter.mpr ⟨mem_univ _,he⟩))
  have ht (a) (ha : R a ∈ trianglePorts R) : a ∈ trianglePorts R := by
    simpa using trianglePorts_symm ha
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  let U := five R p
  let K := univ.image U.pos
  have hp₅ := hfive p hp
  have hu : Function.Injective U.pos := distinct hR h₂ hp₅
  have hk : K.card = 5 := by rw [card_image_of_injective _ hu,card_univ,Fintype.card_fin]
  have hq : ∃ q ∈ S, q ∉ K := by
    by_contra! h
    have := card_le_card (show S ⊆ K from fun a ha => h a ha)
    omega
  obtain ⟨q,hq,hq'⟩ := hq
  have hq₅ := hfive q hq
  let W := five R q
  have hw : Function.Injective W.pos := distinct hR h₂ hq₅
  have back (a : E × Bool) (ha : R a ∈ K) : a ∈ K := by
    obtain ⟨k,_,he⟩ := mem_image.mp ha
    let l := (finRotate 5).symm k
    have hl : l + 1 = k := by
      rw [← finRotate_succ_apply]
      exact Equiv.apply_symm_apply _ k
    refine mem_image.mpr ⟨l,mem_univ _,R.injective ?_⟩
    rw [← step hp₅,hl]
    exact he
  have hd (i j) : U.pos i ≠ W.pos j := by
    intro he
    apply stable_member hq₅ back hq' j
    rw [← show U.pos i = (five R q).pos j from he]
    exact mem_image_of_mem _ (mem_univ _)
  have hj : Function.Injective (port U W) := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hu he)
    · exact (hd i j he).elim
    · exact (hd j i he.symm).elim
    exact congrArg Sum.inr (hw he)
  have hall : univ.image (port U W) = S := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i|j,_,rfl⟩ := mem_image.mp ha
      · exact mem_compl.mpr (stable_member hp₅ ht (mem_compl.mp hp) i)
      exact mem_compl.mpr (stable_member hq₅ ht (mem_compl.mp hq) j)
    rw [hs,card_image_of_injective _ hj,card_univ,Fintype.card_sum,Fintype.card_fin]
  refine ⟨U,W,?_,?_,hj,?_⟩
  · intro i
    change U.pos (finRotate 5 i) = _
    rw [finRotate_succ_apply]
    exact step hp₅ i
  · intro j
    change W.pos (finRotate 5 j) = _
    rw [finRotate_succ_apply]
    exact step hq₅ j
  intro a
  simpa [S] using (show a ∈ univ.image (port U W) ↔ a ∈ S by rw [hall])

/-- Two pentagons and triangles permit a single multiplier for all
nonnegative path lengths. A path with one city identifies the two visits.
The tours serve all symmetric metrics. -/
theorem two_pentagon_tours
    (hc : ∀ p, R (R (R p)) = p ∨ (R ^ 5) p = p)
    (hn : ((trianglePorts R)ᶜ).card = 10) :
    ∃ n : ℕ, 0 < n ∧ ∀ {V : Type} [Fintype V] [DecidableEq V],
      3 ≤ Fintype.card V → ∀ (r : V) (L : E → List V) (x : V → V → ℝ),
      (∀ e f, e ≠ f → (L e).Disjoint (L f)) →
      (∀ v, ∃ e, v ∈ L e) → (∀ e, 1 ≤ (L e).length) →
      SubtourFeasible x →
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L R c / 2) →
      EqualTours r x n ∧ ∃ F : Fin (3*n) → V → V → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * n * x u v := by
  by_cases h4 : ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1).card
  · have hcard := card_le_univ ((trianglePorts R)ᶜ)
    rw [hn, Fintype.card_prod, Fintype.card_bool] at hcard
    letI : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hR := CyclePorts.loopless_of_four R h4
    obtain ⟨U,W,hw⟩ := five_pair hR hc hn
    obtain ⟨k,hk,S,hp,hu⟩ := retained_rows hR h4 (no_two hR hc)
    refine ⟨4*k,by positivity,?_⟩
    intro V _ _ hv r L x _ hl hd hx he
    exact hw.tours (by simp) (by simp) hR h4 hk S hp hu hv r L x hl hd hx he
  refine ⟨1,by decide,?_⟩
  intro V _ _ _ r L x hd hl hs hx he
  exact (h4 (CyclePorts.four_of_feasible R r L hd hl hs hx he)).elim

/-- With two pentagons alone no flow hypothesis is necessary.
All orders of the five paths and all nonnegative lengths are allowed. -/
theorem two_pentagons_three (hE : Fintype.card E = 5) (hc : ∀ p, (R ^ 5) p = p)
    {V : Type} [Fintype V] [DecidableEq V] (hV : 3 ≤ Fintype.card V)
    (r : V) (L : E → List V) {x : V → V → ℝ}
    (hd : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hl : ∀ v, ∃ e, v ∈ L e) (hn : ∀ e, 1 ≤ (L e).length)
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = (∑ e, line c (L e)) + portSum r L R c / 2) :
    ThreeWalks x ∧ EqualTours r x 1 := by
  letI : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h4 := CyclePorts.four_of_feasible R r L hd hl hn hx hv
  have hR := CyclePorts.loopless_of_four R h4
  have h₅ (p) : R (R (R p)) = p ∨ (R ^ 5) p = p := Or.inr (hc p)
  have ht (p) : p ∉ trianglePorts R := by
    intro hp
    apply no_two hR h₅ p
    have hh : R (R (R (R (R p)))) = p := hc p
    rwa [(mem_filter.mp hp).2] at hh
  have hcard : ((trianglePorts R)ᶜ).card = 10 := by
    have he : (trianglePorts R)ᶜ = univ := eq_univ_of_forall fun p => mem_compl.mpr (ht p)
    rw [he,card_univ,Fintype.card_prod,Fintype.card_bool,hE]
  obtain ⟨U,W,h⟩ := five_pair hR h₅ hcard
  have hw := h.three_walks r L hd hl hx hv (by simp) (by simp) hn (h.flow ht hR h4)
  exact ⟨hw,hw.budget.equalTours hV r (by decide)⟩

#print axioms two_pentagons_three

#print axioms two_pentagon_tours

end
end RailBridge.CapWord
