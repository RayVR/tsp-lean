import CheckedWitness

/-!
# Threshold search for a strict cut

Clean anchors put all clean cities on the two sides of one score threshold.
Dirty cities can have one of the two side values.
-/

namespace CutSearch

/-- The clean part of the zero side. -/
def cleanLeft {V : Type*} [Fintype V] [DecidableEq V]
    (side dirty : V → Bool) : Finset V :=
  Finset.univ.filter fun x => side x = false ∧ dirty x = false

/-- The clean part of the one side. -/
def cleanRight {V : Type*} [Fintype V] [DecidableEq V]
    (side dirty : V → Bool) : Finset V :=
  Finset.univ.filter fun x => side x = true ∧ dirty x = false

/-- These are the symmetry and clean quartet checks for a cut. -/
def Valid {V : Type*} (cost : V → V → ℚ) (side dirty : V → Bool) : Prop :=
  (∀ i j, cost i j = cost j i) ∧
  ∀ a b x y,
    side a = false → side x = false → side b = true → side y = true →
    dirty a = false → dirty b = false → dirty x = false → dirty y = false →
    a ≠ x → b ≠ y → cost a x + cost b y < cost a b + cost x y

/-- A searchable cut has three clean cities on each side. -/
def Searchable {V : Type*} [Fintype V] [DecidableEq V]
    (cost : V → V → ℚ) (side dirty : V → Bool) : Prop :=
  Valid cost side dirty ∧
    3 ≤ (cleanLeft side dirty).card ∧ 3 ≤ (cleanRight side dirty).card

/-- The general check is the check used by a serialized witness. -/
theorem valid_iff_checkedWitness {n : ℕ} (w : CheckedWitness.CutWitness n) :
    Valid w.cost w.cut w.dirty ↔ CheckedWitness.ValidCut w := Iff.rfl

/-- Compare a city with two opposite anchors. -/
def score {V : Type*} (cost : V → V → ℚ) (a b x : V) : ℚ :=
  cost a x - cost b x

/-- All clean left scores are less than all clean right scores. -/
theorem score_lt_score {V : Type*} {cost : V → V → ℚ} {side dirty : V → Bool}
    (h : Valid cost side dirty) {a b x y : V}
    (ha : side a = false) (hb : side b = true)
    (hx : side x = false) (hy : side y = true)
    (hda : dirty a = false) (hdb : dirty b = false)
    (hdx : dirty x = false) (hdy : dirty y = false)
    (hax : a ≠ x) (hby : b ≠ y) :
    score cost a b x < score cost a b y := by
  have hq := h.2 a y x b ha hx hy hb hda hdy hdx hdb hax hby.symm
  rw [h.1 y b, h.1 x b] at hq
  simp only [score]
  linarith

/-- Give a threshold side to clean cities and an arbitrary side to dirty cities. -/
def proposal {V : Type*} [DecidableEq V] (cost : V → V → ℚ) (dirty assign : V → Bool)
    (a b : V) (threshold : ℚ) (x : V) : Bool :=
  if dirty x then assign x
  else if x = a then false
  else if x = b then true
  else decide (threshold ≤ score cost a b x)

/-- A dirty city keeps its arbitrary proposed side. -/
@[simp] theorem proposal_of_dirty {V : Type*} [DecidableEq V]
    (cost : V → V → ℚ) (dirty assign : V → Bool) (a b : V) (threshold : ℚ)
    {x : V} (hx : dirty x = true) :
    proposal cost dirty assign a b threshold x = assign x := by
  simp [proposal, hx]

/-- More than one available city gives a city different from the specified city. -/
private theorem exists_ne_of_one_lt_card {V : Type*} [DecidableEq V]
    {s : Finset V} (hs : 1 < s.card) (b : V) : ∃ y ∈ s, y ≠ b := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hs
  by_cases hub : u = b
  · exact ⟨v, hv, by intro hvb; exact huv (hub.trans hvb.symm)⟩
  · exact ⟨u, hu, hub⟩

/-- A correct cut supplies a threshold that reconstructs all clean side values. -/
theorem exists_threshold {V : Type*} [Fintype V] [DecidableEq V]
    {cost : V → V → ℚ} {side dirty : V → Bool}
    (h : Valid cost side dirty) {a b : V}
    (ha : side a = false) (hb : side b = true)
    (hda : dirty a = false) (hdb : dirty b = false)
    (hright : 3 ≤ (cleanRight side dirty).card) :
    ∃ threshold : ℚ, ∀ assign x, dirty x = false →
      proposal cost dirty assign a b threshold x = side x := by
  have htwo : 1 < (cleanRight side dirty).card := lt_of_lt_of_le (by decide) hright
  obtain ⟨y₀, hy₀, hy₀b⟩ := exists_ne_of_one_lt_card htwo b
  let rest := (cleanRight side dirty).erase b
  have hyrest : y₀ ∈ rest := Finset.mem_erase.mpr ⟨hy₀b, hy₀⟩
  have hrest : rest.Nonempty := ⟨y₀, hyrest⟩
  let scores := rest.image (score cost a b)
  have hscores : scores.Nonempty := hrest.image _
  let threshold := scores.min' hscores
  refine ⟨threshold, ?_⟩
  intro assign x hdx
  have hab : a ≠ b := by
    intro hab
    subst b
    simp_all
  by_cases hxa : x = a
  · subst x
    simp [proposal, hda, ha]
  by_cases hxb : x = b
  · subst x
    simp [proposal, hdb, hb, hab.symm]
  by_cases hxside : side x = false
  · have hminmem : threshold ∈ scores := Finset.min'_mem scores hscores
    obtain ⟨y, hyrest', hscore⟩ := Finset.mem_image.mp hminmem
    have hyclean : y ∈ cleanRight side dirty := (Finset.mem_erase.mp hyrest').2
    have hy : side y = true ∧ dirty y = false := by
      simpa [cleanRight] using hyclean
    have hyb : y ≠ b := (Finset.mem_erase.mp hyrest').1
    have hlt : score cost a b x < threshold := by
      rw [← hscore]
      exact score_lt_score h ha hb hxside hy.1 hda hdb hdx hy.2 (Ne.symm hxa) (Ne.symm hyb)
    simp [proposal, hdx, hxa, hxb, hxside, not_le.mpr hlt]
  · have hxtrue : side x = true := Bool.eq_true_of_not_eq_false hxside
    have hxclean : x ∈ rest := Finset.mem_erase.mpr ⟨hxb, by simp [cleanRight, hxtrue, hdx]⟩
    have hxscore : score cost a b x ∈ scores := Finset.mem_image.mpr ⟨x, hxclean, rfl⟩
    have hle : threshold ≤ score cost a b x := Finset.min'_le scores _ hxscore
    simp [proposal, hdx, hxa, hxb, hxtrue, hle]

/-- Threshold proposals find a searchable cut if and only if one exists. -/
theorem exists_searchable_iff_threshold {V : Type*} [Fintype V] [DecidableEq V]
    (cost : V → V → ℚ) (dirty : V → Bool) :
    (∃ side, Searchable cost side dirty) ↔
      ∃ a b threshold assign,
        dirty a = false ∧ dirty b = false ∧
        proposal cost dirty assign a b threshold a = false ∧
        proposal cost dirty assign a b threshold b = true ∧
        Searchable cost (proposal cost dirty assign a b threshold) dirty := by
  constructor
  · rintro ⟨side, hvalid, hleft, hright⟩
    have hleftPos : 0 < (cleanLeft side dirty).card := lt_of_lt_of_le (by decide) hleft
    have hrightPos : 0 < (cleanRight side dirty).card := lt_of_lt_of_le (by decide) hright
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hleftPos
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hrightPos
    have ha' : side a = false ∧ dirty a = false := by simpa [cleanLeft] using ha
    have hb' : side b = true ∧ dirty b = false := by simpa [cleanRight] using hb
    obtain ⟨threshold, hthreshold⟩ :=
      exists_threshold hvalid ha'.1 hb'.1 ha'.2 hb'.2 hright
    have heq : proposal cost dirty side a b threshold = side := by
      funext x
      by_cases hdx : dirty x = false
      · exact hthreshold side x hdx
      · have hdx' : dirty x = true := Bool.eq_true_of_not_eq_false hdx
        exact proposal_of_dirty cost dirty side a b threshold hdx'
    refine ⟨a, b, threshold, side, ha'.2, hb'.2, ?_, ?_, ?_⟩
    · rw [heq]
      exact ha'.1
    · rw [heq]
      exact hb'.1
    · rw [heq]
      exact ⟨hvalid, hleft, hright⟩
  · rintro ⟨a, b, threshold, assign, hda, hdb, ha, hb, h⟩
    exact ⟨proposal cost dirty assign a b threshold, h⟩

/-- A pool with more than `k` cities contains a city that is not in each dirty set of cardinality at most `k`. -/
theorem exists_clean_anchor {V : Type*} [DecidableEq V] {pool dirty : Finset V} {k : ℕ}
    (hpool : k < pool.card) (hdirty : dirty.card ≤ k) :
    ∃ x ∈ pool, x ∉ dirty := by
  by_contra hnone
  push_neg at hnone
  have hsub : pool ⊆ dirty := fun x hx => hnone x hx
  have := Finset.card_le_card hsub
  omega

/-- An anchor-score conflict makes one opposite city dirty. -/
theorem anchor_conflict_forces_dirty {V : Type*} {cost : V → V → ℚ}
    {side dirty : V → Bool} (h : Valid cost side dirty) {a b x y : V}
    (ha : side a = false) (hb : side b = true)
    (hx : side x = false) (hy : side y = true)
    (hda : dirty a = false) (hdb : dirty b = false)
    (hax : a ≠ x) (hby : b ≠ y)
    (hconflict : ¬score cost a b x < score cost a b y) :
    dirty x = true ∨ dirty y = true := by
  by_cases hdx : dirty x = false
  · right
    apply Bool.eq_true_of_not_eq_false
    intro hdy
    exact hconflict (score_lt_score h ha hb hx hy hda hdb hdx hdy hax hby)
  · exact Or.inl (Bool.eq_true_of_not_eq_false hdx)

/-- An injective deletion map gives a conflict count no larger than the dirty-set cardinality. -/
theorem forced_deletions_card {V A : Type*} [DecidableEq V] [DecidableEq A]
    {conflicts : Finset A} {dirty : Finset V} (pick : A → V)
    (hpick : ∀ q ∈ conflicts, pick q ∈ dirty)
    (hinjective : Set.InjOn pick ↑conflicts) :
    conflicts.card ≤ dirty.card := by
  have hcard : (conflicts.image pick).card = conflicts.card :=
    Finset.card_image_iff.mpr fun x hx y hy hxy => hinjective hx hy hxy
  rw [← hcard]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
  exact hpick q hq

#print axioms valid_iff_checkedWitness
#print axioms score_lt_score
#print axioms proposal_of_dirty
#print axioms exists_threshold
#print axioms exists_searchable_iff_threshold
#print axioms exists_clean_anchor
#print axioms anchor_conflict_forces_dirty
#print axioms forced_deletions_card

end CutSearch
