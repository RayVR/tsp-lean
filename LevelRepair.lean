import PriceSplice

/-!
# Exchange at a price level

An edge of the shared repair can be necessary for only one color.
One replacement edge suffices if there is a path through edges of lower or equal price.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq E] {g : E → V × V}
    {K F H : Finset E} {w : E → ℝ} {t : ℝ}

/-- Each pair of ends in K lies in one component of F. -/
def Spans (g : E → V × V) (F K : Finset E) : Prop :=
  ∀ f : V → Bool, (∀ d ∈ F, f (g d).1 = f (g d).2) →
    ∀ d ∈ K, f (g d).1 = f (g d).2

private theorem replace_in_repair {X : Finset E} {e : E} (he : e ∈ H)
    (h : Connected g (X ∪ H)) (hjoin : Spans g F {e})
    (hw : 0 ≤ w e) (hcost : ∀ d ∈ F, w d ≤ w e) :
    ∃ D, H.erase e ⊆ D ∧ D ⊆ H.erase e ∪ F ∧ Connected g (X ∪ D) ∧
      ∑ d ∈ D, w d ≤ ∑ d ∈ H, w d := by
  let Y := X ∪ H.erase e
  have h0 : Connected g (insert e Y) := by
    simpa [Y,← union_insert,insert_erase he] using h
  by_cases hY : Connected g Y
  · refine ⟨H.erase e,Subset.rfl,subset_union_left,hY,?_⟩
    exact (le_add_of_nonneg_right hw).trans_eq (sum_erase_add _ _ he)
  have hF : Connected g (Y ∪ F) := by
    intro f hf
    apply h0 f
    intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact hjoin f (fun j hj => hf j (mem_union_right _ hj)) _ (mem_singleton_self _)
    · exact hf d (mem_union_left _ hd)
  obtain ⟨d,hd,_,_,hdc⟩ := transfer_edge (G := ∅) (Subset.refl Y) hF
    (by simpa using h0 : Connected g (insert e Y ∪ ∅)) (by simpa)
  rw [union_insert,union_empty] at hdc
  by_cases hdH : d ∈ H.erase e
  · rw [insert_eq_of_mem (show d ∈ Y from mem_union_right _ hdH)] at hdc
    exact (hY hdc).elim
  refine ⟨insert d (H.erase e),subset_insert _ _,insert_subset (mem_union_right _ hd)
    subset_union_left,?_,?_⟩
  · rwa [union_insert]
  · rw [sum_insert hdH,add_comm]
    exact (add_le_add_left (hcost _ hd) _).trans_eq (sum_erase_add _ _ he)

variable [Fintype E]

/-- The same repair avoids all edges of K for the two colors. -/
theorem Spans.avoid (hs : Spans g F K) (hdis : Disjoint F K)
    (hw : ∀ d, 0 ≤ w d) (hcost : ∀ e ∈ K, ∀ d ∈ F, w d ≤ w e)
    {x : E → Bool} (hc : ∀ b, Connected g (color x b ∪ H)) :
    ∃ D, Disjoint D K ∧ (∀ b, Connected g (color x b ∪ D)) ∧
      ∑ d ∈ D, w d ≤ ∑ d ∈ H, w d := by
  induction hn : (H ∩ K).card using Nat.strong_induction_on generalizing H with
  | h n ih =>
    by_cases h0 : Disjoint H K
    · exact ⟨H,h0,hc,le_rfl⟩
    obtain ⟨e,he,hek⟩ := not_disjoint_iff.mp h0
    have hjoin : Spans g F {e} := by
      intro f hf d hd
      rw [mem_singleton.mp hd]
      exact hs f hf e hek
    obtain ⟨D,hsub,hD,hcon,hprice⟩ :=
      replace_in_repair he (hc (!x e)) hjoin (hw e) (hcost _ hek)
    have hboth : ∀ b, Connected g (color x b ∪ D) := by
      intro b
      by_cases hb : x e = b
      · apply connected_mono (hc b)
        intro d hd
        rcases mem_union.mp hd with hcol|hd
        · exact mem_union_left _ hcol
        by_cases hde : d = e
        · exact mem_union_left _ (by simp [color,hde,hb])
        exact mem_union_right _ (hsub (mem_erase.mpr ⟨hde,hd⟩))
      · have heq : (!x e) = b := by cases ht : x e <;> cases b <;> simp_all only
            [ne_eq,ht,not_true_eq_false,Bool.not_true,Bool.not_false]
        exact heq ▸ hcon
    have hd : D ∩ K ⊆ (H ∩ K).erase e := by
      intro d hd
      obtain ⟨hdD,hdK⟩ := mem_inter.mp hd
      rcases mem_union.mp (hD hdD) with he'|hf
      · exact mem_erase.mpr ⟨(mem_erase.mp he').1,mem_inter.mpr ⟨(mem_erase.mp he').2,hdK⟩⟩
      · exact (disjoint_left.mp hdis hf hdK).elim
    have hlt : (D ∩ K).card < n := by
      rw [← hn]
      exact (card_le_card hd).trans_lt (card_erase_lt_of_mem (mem_inter.mpr ⟨he,hek⟩))
    obtain ⟨D',hd',hc',hle⟩ := ih _ hlt hboth rfl
    exact ⟨D',hd',hc',hle.trans hprice⟩

#print axioms Spans.avoid

/-- Lower the price on K to t. -/
def lowerTo (w : E → ℝ) (K : Finset E) (t : ℝ) (e : E) : ℝ :=
  if e ∈ K then t else w e

omit [Fintype E] in
theorem lowerTo_savings (w : E → ℝ) (K D : Finset E) (t : ℝ) :
    (∑ e ∈ D, w e) - ∑ e ∈ D, lowerTo w K t e = ∑ e ∈ D ∩ K, (w e - t) := by
  rw [← sum_sub_distrib,← filter_mem_eq_inter,sum_filter]
  exact sum_congr rfl (fun e _ => by by_cases he : e ∈ K <;> simp [lowerTo,he])

/-- The total price decrease covers the cost of the smaller set. -/
theorem Spans.lower (hw : ∀ e, 0 ≤ w e) (ht : 0 ≤ t)
    (hK : ∀ e ∈ K, t < w e) (hF : F ⊆ K)
    (hs : Spans g (F ∪ univ.filter fun e => w e ≤ t) K)
    (hpay : 6 * (∑ e ∈ F, (w e - t)) ≤ ∑ e ∈ K, (w e - t))
    {x : E → Bool} (hc : ∀ b, Connected g (color x b ∪ H)) :
    ∃ D, (∀ b, Connected g (color x b ∪ D)) ∧
      6 * (∑ d ∈ D, w d) - ∑ d, w d ≤
      6 * (∑ d ∈ H, lowerTo w K t d) - ∑ d, lowerTo w K t d := by
  let A := F ∪ univ.filter fun e => w e ≤ t
  have ha : Spans g A (K \ F) :=
    fun f hf d hd => hs f hf d (mem_sdiff.mp hd).1
  have hd : Disjoint A (K \ F) := by
    rw [disjoint_left]
    intro e he hk
    obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
    rcases mem_union.mp he with hf|he
    · exact hn hf
    · exact (not_le.mpr (hK _ hk)) (mem_filter.mp he).2
  have hpos (e) : 0 ≤ lowerTo w K t e := by
    unfold lowerTo
    split
    · exact ht
    · exact hw _
  have hle (e) (he : e ∈ K \ F) (d) (hd : d ∈ A) :
      lowerTo w K t d ≤ lowerTo w K t e := by
    simp only [lowerTo,(mem_sdiff.mp he).1,if_true]
    rcases mem_union.mp hd with hf|hd
    · rw [if_pos (hF hf)]
    · split
      · exact le_rfl
      · exact (mem_filter.mp hd).2
  obtain ⟨D,hD,hconn,hcost⟩ := ha.avoid hd hpos hle hc
  refine ⟨D,hconn,?_⟩
  have hsub : D ∩ K ⊆ F := by
    intro e he
    obtain ⟨hd,hk⟩ := mem_inter.mp he
    exact Classical.byContradiction fun hn => disjoint_left.mp hD hd (mem_sdiff.mpr ⟨hk,hn⟩)
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun e => w e - t) hsub
    (fun e hf _ => sub_nonneg.mpr (hK e (hF hf)).le)
  have htotal := lowerTo_savings w K univ t
  rw [univ_inter] at htotal
  linarith only [hcost,htotal,hpay,hsum,lowerTo_savings w K D t]

#print axioms Spans.lower

/-- Contract all edges of price at most t. Compare each set K of edges above t
with a subset F that connects the same components. Only the excess above t counts. -/
def SparseLevels (g : E → V × V) (w : E → ℝ) : Prop :=
  ∀ t ∈ insert 0 (univ.image w), ∀ K F : Finset E, K.Nonempty → (∀ e ∈ K, t < w e) → F ⊆ K →
    Spans g (F ∪ univ.filter fun e => w e ≤ t) K →
      ∑ e ∈ K, (w e - t) < 6 * ∑ e ∈ F, (w e - t)

theorem SparseLevels.density (h : SparseLevels g w) (ha : 0 < t) (hne : K.Nonempty)
    (he : ∀ e ∈ K, w e = t) (hF : F ⊆ K)
    (hs : Spans g (F ∪ univ.filter fun d => w d < t) K) :
    K.card < 6 * F.card := by
  let L := (insert 0 (univ.image w)).filter fun s => s < t
  obtain ⟨s,hs',hmax⟩ := exists_max_image L id ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,ha⟩⟩
  obtain ⟨hs0,hlt⟩ := mem_filter.mp hs'
  have hlow : (univ.filter fun d => w d ≤ s) = univ.filter fun d => w d < t := by
    ext d
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hd => hd.trans_lt hlt,fun hd => hmax _
      (mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ d)),hd⟩)⟩
  have hh := h s hs0 K F hne (fun e hd => by rwa [he e hd]) hF (hlow.symm ▸ hs)
  have hx (A : Finset E) (hA : A ⊆ K) :
      ∑ e ∈ A, (w e - s) = (A.card : ℝ) * (t - s) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun e hmem => by rw [he _ (hA hmem)])
  rw [hx _ (Subset.refl K),hx _ hF,← mul_assoc] at hh
  exact_mod_cast (lt_of_mul_lt_mul_right hh (sub_nonneg.mpr hlt.le))

theorem SparseLevels.cut (h : SparseLevels g w) {e : E} (he : 0 < w e) :
    ∃ f : V → Bool, f (g e).1 ≠ f (g e).2 ∧
      ∀ d, w d < w e → f (g d).1 = f (g d).2 := by
  by_contra! hn
  have hs : Spans g (∅ ∪ univ.filter fun d => w d < w e) {e} := by
    intro f hf d hd
    rw [mem_singleton.mp hd]
    by_contra hne
    obtain ⟨i,hi,hne'⟩ := hn f hne
    exact hne' (hf i (mem_union_right _ (mem_filter.mpr ⟨mem_univ i,hi⟩)))
  have hh := h.density he (singleton_nonempty e)
    (by intro d hd; rw [mem_singleton.mp hd]) (empty_subset _) hs
  simp at hh

end
end RailBridge.Paired

/-!
# How many different positive prices can occur

Each positive level gives a cut with no cheaper edge.
One identification of two labels removes the lowest level.
Cuts at higher levels respect the new labels.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq E] {g : E → V × V}
    {K F H : Finset E} {w : E → ℝ} {t : ℝ}
variable [Fintype E] [Fintype V] [DecidableEq V] [Nonempty V]

omit [DecidableEq E] [Fintype E] in
private theorem levels_lt (g : E → V × V) (w : E → ℝ) (L : Finset ℝ) (p : V → V)
    (hs : ∀ t ∈ L, ∃ e, w e = t ∧ ∃ f : V → Bool, f (g e).1 ≠ f (g e).2 ∧
      (∀ d, w d < t → f (g d).1 = f (g d).2) ∧
      ∀ u v, p u = p v → f u = f v) : L.card < (univ.image p).card := by
  induction L using Finset.strongInductionOn generalizing p with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with rfl|hL
    · simp
    obtain ⟨t,ht,hmin⟩ := exists_min_image L id hL
    obtain ⟨e,he,f,hf,_,hfp⟩ := hs t ht
    let a := p (g e).1
    let b := p (g e).2
    have hab : a ≠ b := fun hh => hf (hfp _ _ hh)
    let q := fun u => if p u = b then a else p u
    have hsub : univ.image q ⊆ (univ.image p).erase b := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      unfold q
      split
      · exact mem_erase.mpr ⟨hab,mem_image_of_mem p (mem_univ _)⟩
      · exact mem_erase.mpr ⟨‹_›,mem_image_of_mem p (mem_univ _)⟩
    have hlt : (L.erase t).card < (univ.image q).card := by
      refine ih _ (erase_ssubset ht) q ?_
      intro s hs'
      obtain ⟨hne,hs'⟩ := mem_erase.mp hs'
      obtain ⟨d,hd,y,hsep,hy,hyp⟩ := hs s hs'
      refine ⟨d,hd,y,hsep,hy,?_⟩
      have heq := hy e (he ▸ lt_of_le_of_ne (hmin s hs') (Ne.symm hne))
      have hold (u) : ∃ i, q u = p i ∧ y u = y i := by
        by_cases hu : p u = b
        · exact ⟨(g e).1,by simp [q,hu,a],(hyp _ _ hu).trans heq.symm⟩
        exact ⟨u,by simp [q,hu],rfl⟩
      intro u v huv
      obtain ⟨i,hi,hyi⟩ := hold u
      obtain ⟨j,hj,hyj⟩ := hold v
      exact hyi.trans ((hyp i j (hi.symm.trans (huv.trans hj))).trans hyj.symm)
    have hq := (card_le_card hsub).trans_lt (card_erase_lt_of_mem
      (show b ∈ univ.image p from mem_image_of_mem p (mem_univ _)))
    rw [card_erase_of_mem ht] at hlt
    omega

/-- The number of positive levels is less than the number of vertices after root removal. -/
theorem SparseLevels.count (h : SparseLevels g w) :
    ((univ.image w).filter fun t => 0 < t).card < Fintype.card V := by
  classical
  suffices ((univ.image w).filter fun t => 0 < t).card < (univ.image (id : V → V)).card by
    simpa using this
  refine levels_lt g w _ id ?_
  intro t ht
  obtain ⟨ht,hpos⟩ := mem_filter.mp ht
  obtain ⟨e,_,rfl⟩ := mem_image.mp ht
  obtain ⟨f,hf,he⟩ := h.cut hpos
  exact ⟨e,rfl,f,hf,he,fun _ _ h => congrArg f h⟩

#print axioms SparseLevels.count

end
end RailBridge.Paired
