import BoundaryPrices.Pairs

/-!
# The least cost against every exterior
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {S : Finset V} {Y W Z A T L : Finset E} {p : E}

/-- Two traces are compatible if only the empty set is common. -/
def Fits (g : E → V × V) (u : V) (S : Finset V) (Y W A : Finset E) (p : E) : Prop :=
  ∀ T, Trace g u S Y A p T → Trace g u Sᶜ W A p T → T = ∅

/-- No pair is excluded as an exterior trace. -/
def Separated (g : E → V × V) (u : V) (S : Finset V) (W A : Finset E) (p : E) : Prop :=
  ∀ T ⊆ A.erase p, T.card = 2 → Trace g u Sᶜ W A p T

omit [Fintype E] [DecidableEq E] in
private theorem missed (hf : ¬ Fits g u S Y W A p) :
    ∃ T, Trace g u S Y A p T ∧ Trace g u Sᶜ W A p T ∧ T ≠ ∅ := by
  unfold Fits at hf
  push_neg at hf
  exact hf

variable {ι : Type} {R : Finset ι} {Y' : ι → Finset E}

omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] in
private theorem cheapest (R : Finset ι) (c : ι → ℝ) :
    ∃ L ⊆ R, L.card ≤ 1 ∧ ∀ i ∈ R, ∃ j ∈ L, c j ≤ c i := by
  classical
  rcases R.eq_empty_or_nonempty with h|h
  · subst R
    exact ⟨∅,by simp⟩
  obtain ⟨j,hj,hm⟩ := exists_min_image R c h
  exact ⟨{j},singleton_subset_iff.mpr hj,by simp,fun i hi => ⟨j,mem_singleton_self _,hm i hi⟩⟩

omit [Fintype E] in
/-- Keep two options. A third option can be necessary only for a separated exterior. -/
theorem retain_pairs (hp : p ∈ A) (ha : A.card = 4)
    (he : ∀ i ∈ R, ∀ T, Trace g u S (Y' i) A p T → Even T.card) (c : ι → ℝ) :
    ∃ K ⊆ R, ∃ D ⊆ R, K.card ≤ 2 ∧ D.card ≤ 1 ∧
      ∀ W i, i ∈ R → Fits g u S (Y' i) W A p →
        ∃ j, (j ∈ K ∨ j ∈ D ∧ Separated g u S W A p) ∧
          Fits g u S (Y' j) W A p ∧ c j ≤ c i := by
  classical
  rcases R.eq_empty_or_nonempty with h|h
  · subst R
    exact ⟨∅,by simp⟩
  obtain ⟨m,hm,hmin⟩ := exists_min_image R c h
  by_cases hfirst : ∀ W, Fits g u S (Y' m) W A p
  · exact ⟨{m},singleton_subset_iff.mpr hm,∅,empty_subset _,by simp,by simp,
      fun W i hi _ => ⟨m,.inl (mem_singleton_self _),hfirst W,hmin _ hi⟩⟩
  push_neg at hfirst
  obtain ⟨W₀,hW⟩ := hfirst
  obtain ⟨T,ht,_,hn⟩ := missed hW
  have ht2 := ht.pair hp ha.le (he _ hm _ ht) hn
  obtain ⟨L,hl,hsize,hbest⟩ := cheapest (R.filter fun j => ¬ Trace g u S (Y' j) A p T) c
  obtain ⟨D,hd,hs,hfull⟩ := cheapest
    (R.filter fun j => ∀ B, Trace g u S (Y' j) A p B → B = ∅) c
  refine ⟨insert m L,insert_subset hm (hl.trans (filter_subset _ _)),D,
    hd.trans (filter_subset _ _),(card_insert_le _ _).trans (by omega),hs,?_⟩
  intro W i hi hf
  by_cases hgood : Fits g u S (Y' m) W A p
  · exact ⟨m,.inl (mem_insert_self _ _),hgood,hmin _ hi⟩
  obtain ⟨B,hb,hout,hnb⟩ := missed hgood
  have eq := trace_unique hp ha.le (he _ hm) hb ht hnb hn
  subst B
  have hdiff : ¬ Trace g u S (Y' i) A p T := fun ht' => hn (hf T ht' hout)
  obtain ⟨j,hj,hle⟩ := hbest i (mem_filter.mpr ⟨hi,hdiff⟩)
  by_cases hj' : Fits g u S (Y' j) W A p
  · exact ⟨j,.inl (mem_insert_of_mem hj),hj',hle⟩
  obtain ⟨L',hy,hz,hy'⟩ := missed hj'
  obtain ⟨hr,hnj⟩ := mem_filter.mp (hl hj)
  have sep : Separated g u S W A p :=
    trace_all_pairs hp ha hout hz ht2 (hy.pair hp ha.le (he _ hr _ hy) hy')
      (by rintro rfl; exact hnj hy)
  have hi' (B) (hb : Trace g u S (Y' i) A p B) : B = ∅ := by
    by_contra hn'
    exact hn' (hf _ hb (sep B hb.erase_subset (hb.pair hp ha.le (he _ hi _ hb) hn')))
  obtain ⟨k,hk,hk'⟩ := hfull i (mem_filter.mpr ⟨hi,hi'⟩)
  exact ⟨k,.inr ⟨hk,sep⟩,fun B hb _ => (mem_filter.mp (hd hk)).2 B hb,hk'⟩

#print axioms retain_pairs

end
end RailBridge.ShorePrice
