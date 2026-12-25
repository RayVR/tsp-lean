import ForkAgreement

/-!
# The monochrome price at each end of an edge

The same gap applies to all the smaller tests. Two different
interior arms contribute to the unused edge budget at a removal.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v u : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {z : Fin 4 → ℝ} {δ : ℝ}

theorem Arms.state_floor (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (t : Rest v) (ht : ∀ i, a i = t → i = 0)
    (hf : TestFloor g t.val r s w (fun y => ∑ b, C b y) δ)
    (hz : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = z (cutState (y ∘ p)))
    {i x H} (hs : smallTest g p a t r w C s i x H) :
    δ + spare a t (w ∘ p) ≤ max (z 0 + 6 * leastArm a t (w ∘ p)) (z 1) := by
  let A := z 0 + 6 * leastArm a t (w ∘ p)
  have hb := (h.removal_floor hl ht hf hz (fun _ => 0) (by simp)).lower i x H hs.1
  have hu := hs.2
  have hh (k : Fin 3) : (A - z 1) / 3 *
      (2 - 3 * diff (x k (.inl false)) (x k (.inl true))) ≤
        max A (z 1) - (A + 2 * z 1) / 3 := by
    unfold diff
    rw [le_sub_iff_add_le]
    split
    · exact le_trans (le_of_eq (by ring)) (le_max_left A (z 1))
    exact le_trans (le_of_eq (by ring)) (le_max_right A (z 1))
  have hsum := sum_le_sum (s := univ) (fun k _ => hh k)
  simp only [rowExcess,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,A] at hb hu hsum
  linarith only [hb,hu,hsum]

#print axioms Arms.state_floor

omit [Fintype V] in
private theorem Arms.spare_other (h : Arms g v p a) (t : Rest v)
    (ht : ∀ i, a i = t → i = 0) (hw : ∀ e, 0 ≤ w e) {d : E}
    (hd : d ∈ star g v) (hu : d ∉ star g t.val) {l : ℝ}
    (hl : ∀ e ∈ star g v, e ≠ d → e ∉ star g t.val → l ≤ w e) :
    let μ := leastArm a t (w ∘ p)
    μ ≤ w d ∧ μ + l ≤ spare a t (w ∘ p) := by
  intro μ
  have hr (i) : p i ∈ star g t.val ↔ a i = t := h.incident i t
  have ha (i : Fin 4) (hi : i ≠ 0) : a i ≠ t := fun he => hi (ht i he)
  let W := w ∘ p
  have hmin (i : Fin 4) (hi : a i ≠ t) : μ ≤ W i := by
    change leastArm a t W ≤ W i
    unfold leastArm
    fin_cases i
    · rw [if_neg (show a 0 ≠ t from hi)]
      exact (min_le_left _ _).trans (min_le_left _ _)
    · split
      · exact min_le_left _ _
      exact (min_le_left _ _).trans (min_le_right _ _)
    · split <;> exact (min_le_right _ _).trans (min_le_left _ _)
    split <;> exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨i,_,rfl⟩ := mem_image.mp (h.image.symm ▸ hd : d ∈ univ.image p)
  refine ⟨hmin i (mt (hr i).mpr hu),?_⟩
  have hl' (k : Fin 4) (hk : a k ≠ t) (hne : k ≠ i) : l ≤ W k :=
    hl _ (h.image ▸ mem_image_of_mem p (mem_univ k)) (h.distinct.ne hne) (mt (hr k).mp hk)
  let L := if a 0 = t then W 0 + W 1 else min (W 0) (W 1)
  obtain ⟨j,hj,hjt,hj'⟩ : ∃ j, (j = 0 ∨ j = 1) ∧ a j ≠ t ∧ W j ≤ L := by
    by_cases h0 : a 0 = t
    · exact ⟨1,.inr rfl,ha 1 (by decide),by simpa [L,h0] using hw (p 0)⟩
    rcases le_total (W 0) (W 1) with he|he
    · exact ⟨0,.inl rfl,h0,by simp [L,h0,he]⟩
    exact ⟨1,.inr rfl,ha 1 (by decide),by simp [L,h0,he]⟩
  change μ + l ≤ L + min (W 2) (W 3)
  by_cases hji : j = i
  · have hi : i = 0 ∨ i = 1 := hji ▸ hj
    exact add_le_add ((hmin j hjt).trans hj')
      (le_min (hl' 2 (ha _ (by decide)) (by omega)) (hl' 3 (ha _ (by decide)) (by omega)))
  rw [add_comm μ]
  exact add_le_add ((hl' j hjt hji).trans hj')
    (le_min (hmin 2 (ha _ (by decide))) (hmin 3 (ha _ (by decide))))

/-- The unused budget contains a second interior arm as well as
the least arm. No circuit through the vertex is required. -/
theorem ForcedPairs.mono_floor (h : ForcedPairs g u r w C s) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hf : TestFloor g u r s w (fun y => ∑ b, C b y) δ)
    {d : E} (hd : d ∈ star g v) (hu : d ∉ star g u) {l : ℝ}
    (hlow : ∀ e ∈ star g v, e ≠ d → e ∉ star g u → l ≤ w e) :
    δ + max l (w d) ≤ C v (fun _ => false) + 5 * w d := by
  have hv : v ≠ u := fun he => hu (he ▸ hd)
  let t : Rest v := ⟨u,hv.symm⟩
  obtain ⟨p,a,z,ha,ht,_,hz,_,hcard,hpair⟩ := h v hv
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hcard)
  obtain ⟨hj,hzj⟩ := (mem_filter.mp hj).2
  obtain ⟨_,hA,hAB,⟨i,x,H,hs⟩,_⟩ := hpair j hj hzj
  have h' := ha.reindex (rerank j)
  have ht' := rerank_root ht hj
  have hb := h'.state_floor hl t ht' hf (ha.rerank_cost hz hj) hs
  have h₀ := hz (fun _ => false) (by simp)
  have hzero : C v (fun _ => false) = z 0 := by simpa [cutState] using h₀
  have hmin := h'.spare_other t ht' hf.nonneg hd hu hlow
  have he := rerank_least (a := a) t (w ∘ p) hj
  have hj' : rerank j 1 = j := Equiv.swap_apply_left 1 j
  dsimp only [Function.comp_apply] at hb
  rw [rerank_fix hj,hj'] at hb
  rw [max_eq_left (by linarith! only [hAB,hA,he] : z j ≤
    z 0 + 6 * leastArm (a ∘ rerank j) t (w ∘ (p ∘ rerank j)))] at hb
  have hsp := spare_min (a := a ∘ rerank j) (u := t) (w := w ∘ (p ∘ rerank j))
    (fun _ => hf.nonneg _)
  rw [add_max,max_le_iff]
  exact ⟨by linarith only [hb,hmin.1,hmin.2,hzero],by linarith only [hb,hmin.1,hsp,hzero]⟩

#print axioms ForcedPairs.mono_floor

/-- A cheap edge forces one positive pair. Its coefficient pays
for both negative coefficients and half the shortfall. -/
theorem ForcedPairs.mark_floor (h : ForcedPairs g u r w C s) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hf : TestFloor g u r s w (fun y => ∑ b, C b y) δ)
    {d : E} (hd : d ∈ star g v) (hu : d ∉ star g u) {l : ℝ}
    (hlow : ∀ e ∈ star g v, e ≠ d → e ∉ star g u → l ≤ w e)
    (P : PairCharges g u C) (m : Fin 3) (hm : ∀ j, j ≠ m → P.a v j ≤ 0) :
    δ + max l (w d) + 2 * ∑ j ∈ univ.erase m, |P.a v j| ≤ 5 * w d + 2 * P.a v m := by
  have h0 := h.mono_floor hl hf hd hu hlow
  rw [P.read _ _ (fun _ => by simp)] at h0
  have he : (∑ j ∈ univ.erase m, |P.a v j|) = -(∑ j ∈ univ.erase m, P.a v j) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj => abs_of_nonpos (hm _ (mem_erase.mp hj).1)
  simp only [diff,if_true,mul_zero,sub_zero,← sum_mul] at h0
  rw [he]
  linarith only [h0,add_sum_erase _ (P.a v) (mem_univ m)]

#print axioms ForcedPairs.mark_floor
end
end RailBridge.Paired
