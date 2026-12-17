import SALifting

/-!
The ordered and canonical Sherali–Adams systems have the same moments.
-/

namespace SAEquivalence

open Finset LiteralLifting LiftedSubtour StandardSA SALifting

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

private def normalize (p : V × V) : V × V :=
  if p.1 < p.2 then p else (p.2,p.1)

omit [Fintype V] in
private theorem normalize_idem (p : V × V) : normalize (normalize p) = normalize p := by
  rcases p with ⟨i,j⟩
  by_cases hij : i < j
  · simp [normalize,hij]
  · by_cases hji : j < i
    · simp [normalize,hij,hji]
    · have h : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      simp [normalize]

omit [Fintype V] in
private theorem canonical_normalize {p : V × V} (hp : p.1 ≠ p.2) :
    ∃ e, canonical p = some e ∧ ordered e = normalize p := by
  rcases p with ⟨i,j⟩
  by_cases hij : i < j
  · exact ⟨⟨(i,j),hij⟩,by simp [canonical,hij,hij.asymm],by simp [ordered,normalize,hij]⟩
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hp)
    exact ⟨⟨(j,i),hji⟩,by simp [canonical,hij,hji,hji.asymm],
      by simp [ordered,normalize,hij]⟩

omit [Fintype V] in
private theorem canonicalSet_eq_image_normalize {S : Finset (V × V)}
    (hS : LoopFree S) :
    (canonicalSet S).image ordered = S.image normalize := by
  induction S using Finset.induction with
  | empty => simp [canonicalSet]
  | @insert p S hp ih =>
      have hsplit := loopFree_insert_iff.mp hS
      obtain ⟨e,he,heq⟩ := canonical_normalize hsplit.1
      rw [canonicalSet_insert_some he,image_insert,heq,ih hsplit.2,image_insert]

omit [Fintype V] in
private theorem loopFree_image_ordered (S : Finset (Edge V)) :
    LoopFree (S.image ordered) := by
  intro p hp
  obtain ⟨e,_,rfl⟩ := mem_image.mp hp
  exact e.2.ne

omit [Fintype V] in
private theorem canonicalSet_image_ordered (S : Finset (Edge V)) :
    canonicalSet (S.image ordered) = S := by
  ext e
  simp only [canonicalSet,mem_biUnion]
  constructor
  · rintro ⟨p,hp,hpe⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    rcases f with ⟨⟨i,j⟩,hij⟩
    have hef : e = ⟨(i,j),hij⟩ := by
      simpa [ordered,canonical,hij,hij.asymm] using hpe
    simpa [hef] using hf
  · intro he
    refine ⟨ordered e,mem_image.mpr ⟨e,he,rfl⟩,?_⟩
    rcases e with ⟨⟨i,j⟩,hij⟩
    simp [ordered,canonical,hij,hij.asymm]

private theorem moment_normalize {t : ℕ} {m : Finset (V × V) → ℝ}
    (h : Signed t m) (p : V × V) (hp : p.1 ≠ p.2)
    (T : Finset (V × V)) (hT : T.card ≤ t) :
    m (insert p T) = m (insert (normalize p) T) := by
  rcases p with ⟨i,j⟩
  by_cases hij : i < j
  · simp [normalize,hij]
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hp)
    have hf := h.tests T [] (by simpa using hT)
    simpa [normalize,hij] using hf.symm i j

private theorem moment_image_normalize {t : ℕ} {m : Finset (V × V) → ℝ}
    (h : Signed t m) (A S : Finset (V × V)) (hAS : Disjoint A S)
    (hcard : (A ∪ S).card ≤ t+1) (hS : LoopFree S) :
    m (A ∪ S) = m (A ∪ S.image normalize) := by
  induction S using Finset.induction generalizing A with
  | empty => simp
  | @insert p S hp ih =>
      have hsplit := loopFree_insert_iff.mp hS
      have hpA : p ∉ A := by
        intro hpA
        exact Finset.disjoint_left.mp hAS hpA (mem_insert_self p S)
      have hdisj : Disjoint A S := hAS.mono_right (subset_insert p S)
      have hpT : p ∉ A ∪ S := by simp [hp,hpA]
      have hbase : (A ∪ S).card ≤ t := by
        have hins : (insert p (A ∪ S)).card ≤ t+1 := by
          simpa [union_insert] using hcard
        rw [card_insert_of_not_mem hpT] at hins
        omega
      have hreplace := moment_normalize h p hsplit.1 (A ∪ S) hbase
      by_cases hn : normalize p ∈ A ∪ S
      · have hn' : normalize p ∈ A ∪ S.image normalize := by
          rcases mem_union.mp hn with hnA | hnS
          · exact mem_union_left _ hnA
          · apply mem_union_right
            exact mem_image.mpr ⟨normalize p,hnS,normalize_idem p⟩
        calc
          m (A ∪ insert p S) = m (insert p (A ∪ S)) := by rw [union_insert]
          _ = m (insert (normalize p) (A ∪ S)) := hreplace
          _ = m (A ∪ S) := by rw [insert_eq_of_mem hn]
          _ = m (A ∪ S.image normalize) :=
            ih A hdisj (by omega) hsplit.2
          _ = m (A ∪ (insert p S).image normalize) := by
            rw [image_insert,union_insert,insert_eq_of_mem hn']
      · have hnA : normalize p ∉ A := fun hA => hn (mem_union_left _ hA)
        have hnS : normalize p ∉ S := fun hS => hn (mem_union_right _ hS)
        have hnewDisj : Disjoint (insert (normalize p) A) S := by
          rw [disjoint_left]
          intro x hx hxs
          rcases mem_insert.mp hx with rfl | hxA
          · exact hnS hxs
          · exact Finset.disjoint_left.mp hdisj hxA hxs
        have hnewCard : ((insert (normalize p) A) ∪ S).card ≤ t+1 := by
          rw [insert_union,card_insert_of_not_mem hn]
          omega
        calc
          m (A ∪ insert p S) = m (insert p (A ∪ S)) := by rw [union_insert]
          _ = m (insert (normalize p) (A ∪ S)) := hreplace
          _ = m ((insert (normalize p) A) ∪ S) := by rw [insert_union]
          _ = m ((insert (normalize p) A) ∪ S.image normalize) :=
            ih (insert (normalize p) A) hnewDisj hnewCard hsplit.2
          _ = m (A ∪ (insert p S).image normalize) := by
            rw [image_insert,insert_union,union_insert]

omit [Fintype V] in
/-- The canonical restriction is a left inverse on truncated standard moments. -/
theorem ofOrdered_orderedMoment_of_truncated {t : ℕ} {y : Finset (Edge V) → ℝ}
    (h : ∀ S, t+1 < S.card → y S = 0) : ofOrdered t (orderedMoment y) = y := by
  funext S
  by_cases hcard : S.card ≤ t+1
  · rw [ofOrdered,if_pos hcard,orderedMoment,
      if_pos (loopFree_image_ordered S),canonicalSet_image_ordered]
  · rw [ofOrdered,if_neg hcard,h S (not_le.mp hcard)]

/-- The canonical restriction is a left inverse on feasible standard moments. -/
theorem ofOrdered_orderedMoment {t : ℕ} {y : Finset (Edge V) → ℝ}
    (h : Feasible t y) : ofOrdered t (orderedMoment y) = y :=
  ofOrdered_orderedMoment_of_truncated h.truncated

/-- Canonicalization preserves each ordered moment through degree `t+1`. -/
theorem orderedMoment_ofOrdered {t : ℕ} {m : Finset (V × V) → ℝ}
    (h : Signed t m) (S : Finset (V × V)) (hcard : S.card ≤ t+1) :
    orderedMoment (ofOrdered t m) S = m S := by
  by_cases hS : LoopFree S
  · rw [orderedMoment,if_pos hS,ofOrdered,
      if_pos ((canonicalSet_card_le S).trans hcard)]
    rw [canonicalSet_eq_image_normalize hS]
    simpa using (moment_image_normalize h ∅ S (by simp) (by simpa) hS).symm
  · rw [orderedMoment,if_neg hS]
    simp only [LoopFree,not_forall,not_not] at hS
    obtain ⟨p,hpS,hloop⟩ := hS
    rcases p with ⟨i,j⟩
    simp only at hloop
    subst j
    let T := S.erase (i,i)
    have hT : T.card ≤ t := by
      rw [card_erase_of_mem hpS]
      omega
    have hf := h.tests T [] (by simpa using hT)
    have hdiag : m (insert (i,i) T) = 0 := by
      simpa using hf.diag i
    rw [insert_erase hpS] at hdiag
    exact hdiag.symm

/-- For truncated standard moments, feasibility is equivalent to the signed condition on the ordered extension. -/
theorem feasible_iff_signed_orderedMoment {t : ℕ} {y : Finset (Edge V) → ℝ}
    (htrunc : ∀ S, t+1 < S.card → y S = 0) :
    Feasible t y ↔ Signed t (orderedMoment y) := by
  constructor
  · exact SALifting.to_signed
  · intro h
    have hf := StandardSA.of_signed h
    rw [ofOrdered_orderedMoment_of_truncated htrunc] at hf
    exact hf

/-- Standard and ordered witnesses have the same projected existence properties. -/
theorem exists_feasible_iff_exists_signed {t : ℕ} (P : (V → V → ℝ) → Prop) :
    (∃ y, Feasible t y ∧ P (projection y)) ↔
      ∃ m, Signed t m ∧ P (fun i j => m {(i,j)}) := by
  constructor
  · rintro ⟨y,hy,hP⟩
    refine ⟨orderedMoment y,SALifting.to_signed hy,?_⟩
    simpa only [SALifting.projection_orderedMoment] using hP
  · rintro ⟨m,hm,hP⟩
    refine ⟨ofOrdered t m,StandardSA.of_signed hm,?_⟩
    have heq : projection (ofOrdered t m) = fun i j => m {(i,j)} := by
      funext i j
      exact StandardSA.projection_ofOrdered hm i j
    rw [heq]
    exact hP

#print axioms ofOrdered_orderedMoment_of_truncated
#print axioms ofOrdered_orderedMoment
#print axioms orderedMoment_ofOrdered
#print axioms feasible_iff_signed_orderedMoment
#print axioms exists_feasible_iff_exists_signed

end

end SAEquivalence
