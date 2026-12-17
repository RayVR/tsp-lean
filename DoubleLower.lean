import DoubleArcs

/-!
# A tour lower bound for two complementary parity copies

The proof reads one parity copy. Terminal links cannot change the direction in a block.
Only nonterminal vertices need unique incident arcs.
-/

namespace DoubleOrder

open Finset TSPRealTours XorExpansion XorTour Node TripleMetric

noncomputable section

variable {n : ℕ}

private def nonterminal : Node n → Prop
  | terminal _ _ => False
  | _ => True

section InternalDirection

variable {P : Ports n} {b : Eqn n → Bool}
    {D : Finset (Node n)} {R : Node n → Node n → Prop}
    (ha : ∀ u v, R u v → Arc P b u v)
    (ho : ∀ u, nonterminal u → u ∉ D → ∃! v, R u v)
    (hi : ∀ v, nonterminal v → v ∉ D → ∃! u, R u v)
    (hne : ∀ u ∉ D, ∀ v ∉ D, R u v → ¬R v u)

include ha ho hi hne

private theorem guard_orientation_internal (v : Block n) (k : Fin 17)
    (hl : prev v k ∉ D) (hr : post v k ∉ D) (hg : guardNode v k ∉ D) :
    (R (prev v k) (guardNode v k) ∧ R (guardNode v k) (post v k)) ∨
    (R (guardNode v k) (prev v k) ∧ R (post v k) (guardNode v k)) := by
  obtain ⟨x, hx, _⟩ := hi _ (by simp [nonterminal]) hg
  obtain ⟨y, hy, _⟩ := ho _ (by simp [nonterminal]) hg
  have hxin := (guard_in P b v k x).mp (ha _ _ hx)
  have hyout := (guard_out P b v k y).mp (ha _ _ hy)
  rcases hxin with rfl | rfl <;> rcases hyout with rfl | rfl
  · exact (hne _ hl _ hg hx hy).elim
  · exact .inl ⟨hx, hy⟩
  · exact .inr ⟨hy, hx⟩
  · exact (hne _ hr _ hg hx hy).elim

private theorem neighbors_internal {v : Block n} (h : CleanBlock D v) (k : Fin 17) :
    (R (prev v k) (guardNode v k) ∧ R (guardNode v k) (post v k)) ∨
    (R (guardNode v k) (prev v k) ∧ R (post v k) (guardNode v k)) := by
  refine guard_orientation_internal ha ho hi hne v k ?_ ?_ (h.2.1 k)
  · rcases prev_kind v k with ht | ⟨j, _, hj⟩
    · rw [ht]
      exact h.1 _
    · rw [hj]
      exact h.2.2.2 _
  · rcases post_kind v k with ht | ⟨j, _, hj⟩
    · rw [ht]
      exact h.1 _
    · rw [hj]
      exact h.2.2.1 _

omit hne in
private theorem same_orientation_internal {v : Block n} (h : CleanBlock D v) (j : Fin 16) :
    R (guardNode v j.castSucc) (left (v, j)) ↔
      R (right (v, j)) (guardNode v j.succ) := by
  have hl := h.2.2.1 j
  have hr := h.2.2.2 j
  constructor
  · intro hg
    obtain ⟨u, hu, _⟩ := ho _ (by simp [nonterminal]) hr
    rcases from_right (ha _ _ hu) with rfl | rfl
    · exact hu
    · cases (hi _ (by simp [nonterminal]) hl).unique hu hg
  · intro hg
    obtain ⟨u, hu, _⟩ := hi _ (by simp [nonterminal]) hl
    rcases into_left (ha _ _ hu) with rfl | rfl
    · exact hu
    · cases (ho _ (by simp [nonterminal]) hr).unique hu hg

private theorem guard_equal_internal {v : Block n} (h : CleanBlock D v) (k : Fin 17) :
    R (prev v k) (guardNode v k) ↔ R (guardNode v k) (post v k) := by
  rcases neighbors_internal ha ho hi hne h k with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact iff_of_true hl hr
  · exact iff_of_false
      (fun h' ↦ prev_ne_post v k ((hi _ (by simp [nonterminal]) (h.2.1 k)).unique h' hr))
      (fun h' ↦ prev_ne_post v k ((ho _ (by simp [nonterminal]) (h.2.1 k)).unique hl h'))

/-- The direction lemma needs degree conditions only at nonterminal vertices. -/
private theorem read_direction_internal {v : Block n} (h : CleanBlock D v) (k : Fin 17) :
    sense R v = true ↔ R (prev v k) (guardNode v k) := by
  induction k using Fin.induction with
  | zero => simp [sense]
  | succ j ih =>
      rw [ih, guard_equal_internal ha ho hi hne h, post_cast, prev_succ]
      exact same_orientation_internal ha ho hi h j

private theorem clause_arc_internal {w : Cell n} {q : Clause n}
    (hc : CleanBlock D w.1) (hat : Attach P b w q) :
    sense R w.1 = true ↔ R (left w) (clause q) := by
  rcases w with ⟨v, j⟩
  change CleanBlock D v at hc
  change sense R v = true ↔ _
  rw [read_direction_internal ha ho hi hne hc j.castSucc,
    guard_equal_internal ha ho hi hne hc, post_cast]
  constructor
  · intro hg
    obtain ⟨u, hu, _⟩ := ho _ (by simp [nonterminal]) (hc.2.2.1 j)
    rcases from_left (ha _ _ hu) with rfl | ⟨_, hn⟩ | ⟨t, rfl, ht⟩
    · exact (hne _ (hc.2.1 _) _ (hc.2.2.1 _) hg hu).elim
    · exact (hn ⟨q, hat⟩).elim
    · rwa [unique_attach P b ht hat] at hu
  · intro hq
    have h := neighbors_internal ha ho hi hne hc j.castSucc
    rw [post_cast] at h
    rcases h with ⟨_, hr⟩ | ⟨_, hl⟩
    · exact hr
    · cases (ho _ (by simp [nonterminal]) (hc.2.2.1 j)).unique hl hq

private theorem clean_parity_internal {i : Eqn n} (hc : CleanRow P b D i) :
    parity P (inputs (sense R)) i = b i := by
  apply parity_of_exact
  intro t
  obtain ⟨u, hu, huniq⟩ := hi _ (by simp [nonterminal]) (hc.1 t)
  obtain ⟨w, rfl, hw⟩ := into_clause (ha _ _ hu)
  refine ⟨w, ⟨hw, (clause_arc_internal ha ho hi hne (hc.2 t w hw) hw).mpr hu⟩, ?_⟩
  rintro w' ⟨hw', hactive⟩
  have h := huniq (left w')
    ((clause_arc_internal ha ho hi hne (hc.2 t w' hw') hw').mp hactive)
  exact Node.left.inj h

/-- At most sixteen equations meet each vertex in the error set. -/
private theorem violation_count_internal :
    (univ.filter fun i ↦ parity P (inputs (sense R)) i ≠ b i).card ≤ 16 * D.card := by
  obtain ⟨hs, hclean⟩ := dirty_rows P b D
  refine (card_le_card ?_).trans hs
  intro i h
  by_contra hn
  exact (mem_filter.mp h).2 (clean_parity_internal ha ho hi hne (hclean i hn))

end InternalDirection

private def terminalNode : Node n → Prop
  | terminal _ _ => True
  | _ => False

private theorem terminalNode_iff (u : Node n) :
    terminalNode u ↔ ∃ B t, u = terminal B t := by
  cases u <;> simp [terminalNode]

private theorem nonterminal_iff (u : Node n) : nonterminal u ↔ ¬terminalNode u := by
  cases u <;> simp [nonterminal, terminalNode]

private def projected (D : Finset (Point n)) : Finset (Node n) :=
  D.image Prod.snd

private def restricted (R : Point n → Point n → Prop) (u v : Node n) : Prop :=
  R (false, u) (false, v) ∧ ¬(terminalNode u ∧ terminalNode v)

private theorem not_mem_false_of_not_mem_projected {D : Finset (Point n)} {u : Node n}
    (hu : u ∉ projected D) : (false, u) ∉ D := by
  intro h
  exact hu (mem_image.mpr ⟨(false, u), h, rfl⟩)

private theorem projected_card_le (D : Finset (Point n)) :
    (projected D).card ≤ D.card :=
  card_image_le

private theorem restricted_arc {P : Ports n} {b : Eqn n → Bool}
    {R : Point n → Point n → Prop}
    (ha : ∀ u v, R u v → allowed P b u v) {u v : Node n}
    (h : restricted R u v) : Arc P b u v := by
  rcases ha _ _ h.1 with hArc | hterm
  · have hflip : flip false b = b := by
      funext i
      simp [flip]
    simpa only [hflip] using hArc.2
  · apply (h.2 ⟨?_, ?_⟩).elim
    · exact (terminalNode_iff u).mpr hterm.2.1
    · exact (terminalNode_iff v).mpr hterm.2.2

private theorem restricted_out {D : Finset (Point n)} {R : Point n → Point n → Prop}
    {P : Ports n} {b : Eqn n → Bool}
    (ha : ∀ u v, R u v → allowed P b u v)
    (ho : ∀ u ∉ D, ∃! v, R u v) (u : Node n) (hu : nonterminal u)
    (hclean : u ∉ projected D) : ∃! v, restricted R u v := by
  obtain ⟨z, hz, huniq⟩ := ho (false, u) (not_mem_false_of_not_mem_projected hclean)
  have hallowed := ha _ _ hz
  have hcopy : z.1 = false := by
    rcases hallowed with hArc | hterm
    · exact hArc.1.symm
    · exact ((nonterminal_iff u).mp hu
          ((terminalNode_iff u).mpr hterm.2.1)).elim
  have hzpair : z = (false, z.2) := by
    apply Prod.ext
    · exact hcopy
    · rfl
  refine ⟨z.2, ⟨?_, ?_⟩, ?_⟩
  · rw [hzpair] at hz
    exact hz
  · intro hterm
    exact ((nonterminal_iff u).mp hu hterm.1).elim
  · intro v hv
    have h := huniq (false, v) hv.1
    exact congrArg Prod.snd h

private theorem restricted_in {D : Finset (Point n)} {R : Point n → Point n → Prop}
    {P : Ports n} {b : Eqn n → Bool}
    (ha : ∀ u v, R u v → allowed P b u v)
    (hi : ∀ v ∉ D, ∃! u, R u v) (v : Node n) (hv : nonterminal v)
    (hclean : v ∉ projected D) : ∃! u, restricted R u v := by
  obtain ⟨z, hz, huniq⟩ := hi (false, v) (not_mem_false_of_not_mem_projected hclean)
  have hallowed := ha _ _ hz
  have hcopy : z.1 = false := by
    rcases hallowed with hArc | hterm
    · exact hArc.1
    · exact ((nonterminal_iff v).mp hv
          ((terminalNode_iff v).mpr hterm.2.2)).elim
  have hzpair : z = (false, z.2) := by
    apply Prod.ext
    · exact hcopy
    · rfl
  refine ⟨z.2, ⟨?_, ?_⟩, ?_⟩
  · rw [hzpair] at hz
    exact hz
  · intro hterm
    exact ((nonterminal_iff v).mp hv hterm.2).elim
  · intro u hu
    have h := huniq (false, u) hu.1
    exact congrArg Prod.snd h

private theorem restricted_reverse {D : Finset (Point n)}
    {R : Point n → Point n → Prop}
    (hne : ∀ u ∉ D, ∀ v ∉ D, R u v → ¬R v u)
    (u : Node n) (hu : u ∉ projected D) (v : Node n) (hv : v ∉ projected D)
    (huv : restricted R u v) : ¬restricted R v u := by
  intro hvu
  exact hne (false, u) (not_mem_false_of_not_mem_projected hu)
    (false, v) (not_mem_false_of_not_mem_projected hv) huv.1 hvu.1

/-- The lower bound for a triple-city tour includes one unit for each 32 parity violations. -/
theorem triple_tour_lower (P : Ports n) (b : Eqn n → Bool)
    (hb : ∀ x, n ≤ (univ.filter fun i ↦ parity P x i ≠ b i).card)
    {a : City (Point n)} {l : List (City (Point n))} (ht : IsTour a l) :
    (Fintype.card (City (Point n)) : ℝ) + (n : ℝ) / 32 ≤
      pathCost (TripleMetric.cost (allowed P b)) a l a := by
  have hnpos : 0 < n := by
    have hnode : 0 < Fintype.card (Node n) :=
      Fintype.card_pos_iff.mpr ⟨a.1.2⟩
    rw [node_card] at hnode
    omega
  have hcard : 3 ≤ Fintype.card (Point n) := by
    simp only [Point, Fintype.card_prod, Fintype.card_bool, node_card]
    omega
  obtain ⟨D, R, hprice, ha, ho, hi, hne⟩ :=
    TripleMetric.tour_reduction (allowed P b) (allowed_loopless P b) hcard ht
  let D₀ := projected D
  let R₀ := restricted R
  have hviol :
      (univ.filter fun i ↦ parity P (inputs (sense R₀)) i ≠ b i).card ≤
        16 * D₀.card := by
    exact violation_count_internal
      (fun _ _ h ↦ restricted_arc ha h)
      (fun u hu hD ↦ restricted_out ha ho u hu hD)
      (fun v hv hD ↦ restricted_in ha hi v hv hD)
      (fun u hu v hv h ↦ restricted_reverse hne u hu v hv h)
  have hnD : n ≤ 16 * D.card :=
    (hb (inputs (sense R₀))).trans
      (hviol.trans (Nat.mul_le_mul_left 16 (projected_card_le D)))
  have hnDreal : (n : ℝ) ≤ 16 * (D.card : ℝ) := by
    exact_mod_cast hnD
  linarith

#print axioms triple_tour_lower

/-- Each directed tour pays the same parity-violation charge. -/
theorem directed_tour_lower (P : Ports n) (b : Eqn n → Bool)
    (hb : ∀ x, n ≤ (univ.filter fun i ↦ parity P x i ≠ b i).card)
    {a : Point n} {l : List (Point n)} (ht : IsTour a l) :
    (Fintype.card (Point n) : ℝ) + (n : ℝ) / 32 ≤
      pathCost (DirectedCharge.cost (allowed P b)) a l a := by
  have hnpos : 0 < n := by
    have hnode : 0 < Fintype.card (Node n) :=
      Fintype.card_pos_iff.mpr ⟨a.2⟩
    rw [node_card] at hnode
    omega
  have hcard : 3 ≤ Fintype.card (Point n) := by
    simp only [Point, Fintype.card_prod, Fintype.card_bool, node_card]
    omega
  obtain ⟨D, R, hprice, ha, ho, hi, hne⟩ :=
    DirectedCharge.tour_reduction (allowed P b) hcard ht
  let D₀ := projected D
  let R₀ := restricted R
  have hviol :
      (univ.filter fun i ↦ parity P (inputs (sense R₀)) i ≠ b i).card ≤
        16 * D₀.card := by
    exact violation_count_internal
      (fun _ _ h ↦ restricted_arc ha h)
      (fun u hu hD ↦ restricted_out ha ho u hu hD)
      (fun v hv hD ↦ restricted_in ha hi v hv hD)
      (fun u hu v hv h ↦ restricted_reverse hne u hu v hv h)
  have hnD : n ≤ 16 * D.card :=
    (hb (inputs (sense R₀))).trans
      (hviol.trans (Nat.mul_le_mul_left 16 (projected_card_le D)))
  have hnDreal : (n : ℝ) ≤ 16 * (D.card : ℝ) := by
    exact_mod_cast hnD
  linarith

#print axioms directed_tour_lower

end

end DoubleOrder
