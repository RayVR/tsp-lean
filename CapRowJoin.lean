import CapRowDegree

/-!
# The first exchange can join the two strands of a marked path

A double use takes the head tip away from its own path. The interior cities
still identify the path. The single cap uses connect these representatives.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset CircuitSwitch

variable {I : Type} {n : ℕ} {R : Equiv.Perm (I × Bool)} (d : CapRow R)

/-- Only a marked path with a single shortcut at each end can need a merger. -/
def merges (i : I) : Prop :=
  d.u i = 0 ∧ d.x (i,false) = 0 ∧ d.y (i,false) = 1 ∧ d.x (i,true) = 0 ∧ d.y (i,true) = 1

instance (i : I) : Decidable (d.merges i) := by unfold merges; infer_instance

private theorem zero_edges (f : City I (n+2) → Bool) (i : I) (hz : d.price (cutCost f) i = 0) :
    (∀ t, t < n+4 → d.straight n i t = 1 →
      f (word R n i t) = f (word R n i (t+1))) ∧
    (∀ t, t < n+3 → d.across n i t = 1 →
      f (word R n i t) = f (word R n i (t+2))) := by
  let a t := (d.straight n i t : ℝ) * leg R (cutCost f) i t
  let b t := (d.across n i t : ℝ) * jump R (cutCost f) i t
  have ha (t) : 0 ≤ a t := mul_nonneg (by positivity) (cutCost_nonneg f _ _)
  have hb (t) : 0 ≤ b t := mul_nonneg (by positivity) (cutCost_nonneg f _ _)
  have he : (∑ t ∈ range (n+4), a t) + (∑ t ∈ range (n+3), b t) = 0 := hz
  obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (sum_nonneg fun t _ => ha t)
    (sum_nonneg fun t _ => hb t)).mp he
  constructor
  · intro t ht hu
    have h := (sum_eq_zero_iff_of_nonneg (fun t _ => ha t)).mp h1 t (mem_range.mpr ht)
    simpa [a,hu,leg,cutCost_eq] using h
  · intro t ht hu
    have h := (sum_eq_zero_iff_of_nonneg (fun t _ => hb t)).mp h2 t (mem_range.mpr ht)
    simpa [b,hu,jump,cutCost_eq] using h

private theorem zero_ends (f : City I (n+2) → Bool) (p : I × Bool)
    (hz : d.price (cutCost f) p.1 = 0) :
    (d.x p = 1 → f (tip _ p) = f (tip _ (R p))) ∧
    (d.y p = 1 → f (inner n p) = f (tip _ (R p))) ∧
    (d.y p = 0 → f (tip _ p) = f (inner n p)) := by
  obtain ⟨i,b⟩ := p
  obtain ⟨hl,hj⟩ := d.zero_edges f i hz
  have h0 : word R n i 1 = tip _ (i,false) := by simp [word,tip]
  have h1 : word R n i 2 = inner n (i,false) := by rw [word,dif_pos (by omega)]; rfl
  have h2 : word R n i (n+2) = inner n (i,true) := word_city R i (Fin.last (n+1)).castSucc
  have h3 : word R n i (n+3) = tip _ (i,true) := word_city R i (Fin.last (n+2))
  have hq : word R n i 0 = tip _ (R (i,false)) := rfl
  cases b
  · refine ⟨fun hx => ?_,fun hy => ?_,fun hy => ?_⟩
    · simpa only [hq,h0,zero_add] using (hl 0 (by omega) (by simp [straight,hx])).symm
    · simpa only [hq,h1,zero_add] using (hj 0 (by omega) (by simp [across,hy])).symm
    · simpa only [h0,h1] using hl 1 (by omega)
        (by simp [straight,hy,show 1 ≠ n+3 by omega])
  · refine ⟨fun hx => ?_,fun hy => ?_,fun hy => ?_⟩
    · simpa only [h3,word_top] using hl (n+3) (by omega) (by simp [straight,hx])
    · simpa only [h2,word_top] using hj (n+2) (by omega) (by simp [across,hy])
    · simpa only [h2,h3] using (hl (n+2) (by omega)
        (by simp [straight,hy,show n+2 ≠ 1 by omega])).symm

/-- All interior cities have the same color. On a marked path this includes
both tips, even when only one of the two ports has single uses. -/
private theorem inside (f : City I (n+2) → Bool) (i : I)
    (hz : d.price (cutCost f) i = 0)
    (hm : d.merges i → f (word R n i 1) = f (word R n i 2)) (t : ℕ)
    (ht : (2 ≤ t ∧ t ≤ n+2) ∨ (d.u i = 0 ∧ 1 ≤ t ∧ t ≤ n+3)) :
    f (word R n i t) = f (word R n i 2) := by
  obtain ⟨hl,hj⟩ := d.zero_edges f i hz
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h1 : t = 1
    · subst t
      have hu : d.u i = 0 := by omega
      by_cases hy : d.y (i,false) = 0
      · exact hl 1 (by omega) (by simp [straight,hy,show 1 ≠ n+3 by omega])
      have hy1 : d.y (i,false) = 1 := (d.short _).antisymm (Nat.pos_of_ne_zero hy)
      by_cases hx : d.x (i,false) = 0
      · by_contra hne
        have hdiff (a : ℕ) (ha : a ≤ n+1) :
            f (word R n i (a+1)) ≠ f (word R n i (a+2)) := by
          induction a with
          | zero => exact hne
          | succ a ih =>
            have h := hj (a+1) (by omega) (by
              rw [across,if_neg (by omega),if_neg (by omega),hu])
            exact fun he => ih (by omega) (h.trans he.symm)
        have hupp := hdiff (n+1) le_rfl
        have hb : d.y (i,true) = 1 := by
          by_contra h
          have hy0 : d.y (i,true) = 0 := by have := d.short (i,true); omega
          exact hupp (hl (n+2) (by omega) (by
            simp [straight,hy0,show n+2 ≠ 1 by omega]))
        have ha : d.x (i,true) = 0 := by
          by_contra h
          have hx1 : d.x (i,true) = 1 := by have := d.direct (i,true); omega
          exact hupp ((hj (n+2) (by omega) (by simp [across,hb])).trans
            (hl (n+3) (by omega) (by simp [straight,hx1])).symm)
        exact hne (hm ⟨hu,hx,hy1,ha,hb⟩)
      have hx1 : d.x (i,false) = 1 := (d.direct _).antisymm (Nat.pos_of_ne_zero hx)
      exact (hl 0 (by omega) (by simp [straight,hx1])).symm.trans
        (hj 0 (by omega) (by simp [across,hy1]))
    by_cases h2 : t = 2
    · rw [h2]
    by_cases hu : d.u i = 0
    · have he := hj (t-2) (by omega) (by
        rw [across,if_neg (by omega),if_neg (by omega),hu])
      rw [Nat.sub_add_cancel (by omega : 2 ≤ t)] at he
      exact he.symm.trans (ih _ (by omega) (by omega))
    have hu1 : d.u i = 1 := (d.unit _).antisymm (Nat.pos_of_ne_zero hu)
    have he := hl (t-1) (by omega) (by
      rw [straight,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),hu1])
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at he
    exact he.symm.trans (ih _ (by omega) (by omega))

variable [Fintype I]

/-- The selected sites suffice to join all components. -/
theorem join (f : City I (n+2) → Bool) (hz : ∑ i, d.price (cutCost f) i = 0)
    (hm : ∀ i, d.merges i → f (word R n i 1) = f (word R n i 2))
    (hc : ∀ g : I → Bool, (∀ p, f (inner n p) = g p.1) →
      (∀ p, d.x p + d.y p = 1 → g p.1 = g (R p).1) → ∀ i j, g i = g j) :
    ∀ v w, f v = f w := by
  have h0 (i) := (sum_eq_zero_iff_of_nonneg (fun i _ => d.price_nonneg
    (cutCost_nonneg f) i)).mp hz i (mem_univ _)
  let g (i) := f (word R n i 2)
  have hinner (p : I × Bool) : f (inner n p) = g p.1 := by
    obtain ⟨i,b⟩ := p
    cases b
    · have ht : word R n i 2 = inner n (i,false) := by rw [word,dif_pos (by omega)]; rfl
      exact congrArg f ht.symm
    · exact (congrArg f (word_city R i (Fin.last (n+1)).castSucc).symm).trans
        (d.inside f i (h0 i) (hm i) (n+2) (by omega))
  have he (p) := d.zero_ends f p (h0 _)
  have htip (p : I × Bool) (h : d.u p.1 = 0 ∨ d.y p = 0 ∨ d.x p = 1) :
      f (tip _ p) = g p.1 := by
    rcases h with hu | hy | hx
    · let t : Fin (n+3) := (tip (n+2) p).2
      exact (congrArg f (word_city R p.1 t).symm).trans
        (d.inside f _ (h0 _) (hm _) _ (by have := t.isLt; omega))
    · exact ((he p).2.2 hy).trans (hinner p)
    by_cases hy : d.y p = 0
    · exact ((he p).2.2 hy).trans (hinner p)
    have hy1 : d.y p = 1 := (d.short _).antisymm (Nat.pos_of_ne_zero hy)
    exact ((he p).1 hx).trans (((he p).2.1 hy1).symm.trans (hinner p))
  have hsend (p : I × Bool) (h : 0 < d.x p + d.y p) : f (tip _ (R p)) = g p.1 := by
    by_cases hy : d.y p = 0
    · have hx : d.x p = 1 := by have := d.direct p; omega
      exact ((he p).1 hx).symm.trans (htip p (.inr (.inl hy)))
    exact ((he p).2.1 ((d.short _).antisymm (Nat.pos_of_ne_zero hy))).symm.trans (hinner p)
  have hconst : ∀ i j, g i = g j := by
    apply hc g hinner
    intro p hp
    have h := d.balance (R p)
    rw [R.symm_apply_apply,hp] at h
    have := d.unit (R p).1
    have := d.direct (R p)
    have := d.short (R p)
    exact (hsend p (by omega)).symm.trans (htip (R p) (by omega))
  have hall (p : I × Bool) : f (tip _ p) = g p.1 := by
    by_cases h : 0 < d.x (R.symm p) + d.y (R.symm p)
    · simpa only [R.apply_symm_apply] using (hsend _ h).trans (hconst _ p.1)
    have := d.balance p
    have := d.direct p
    exact htip p (by omega)
  have hcity (v : City I (n+2)) : f v = g v.1 := by
    obtain ⟨i,t⟩ := v
    by_cases h : t = 0
    · exact h.symm ▸ hall (i,false)
    by_cases ht : t = Fin.last (n+2)
    · exact ht.symm ▸ hall (i,true)
    change f (i,t) = g i
    rw [← word_city R i t]
    apply d.inside f _ (h0 _) (hm _)
    simp only [Fin.ext_iff,Fin.val_last,Fin.val_zero] at h ht
    omega
  exact fun v w => (hcity v).trans ((hconst _ _).trans (hcity w).symm)

#print axioms join

end RailBridge.Subdivision.Triangles.CapRow
