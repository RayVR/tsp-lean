import CoreWalk

/-!
# Select the two visits at a vertex

Each vertex in the complement of `K` has two visits.
A map can have a different value on each visit.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Each vertex selects the edges of one visit. -/
def visitValue (L : V → Finset E) (p : (V → ZMod 2) × (V → ZMod 2)) (e : E) (v : V) : ZMod 2 :=
  if e ∈ L v then p.1 v else p.2 v

def alongVisits (g : E → V × V) (K : Finset V) (X : Finset E) (L : V → Finset E)
    (p : (V → ZMod 2) × (V → ZMod 2)) : Prop :=
  (∀ v ∈ K, p.1 v = p.2 v) ∧
  (∀ e ∈ X, visitValue L p e (g e).1 = visitValue L p e (g e).2)

def switchVisit (L : V → Finset E) (v : V) (x y : E) : V → Finset E :=
  Function.update L v (insert y ((L v).erase x))

theorem visit_sum (K : Finset V) (X : Finset E) (L : V → Finset E)
    (he : EvenState g X) (hL : ∀ v ∉ K, (L v ∩ (X ∩ border g {v})).card = 2)
    (p : (V → ZMod 2) × (V → ZMod 2)) (hp : ∀ v ∈ K, p.1 v = p.2 v) :
    (∑ e ∈ X, (visitValue L p e (g e).1 + visitValue L p e (g e).2)) = 0 := by
  have h := he p.2
  rw [incidence_sum g X (fun _ v => p.2 v)] at h
  rw [incidence_sum g X (visitValue L p), ← h]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ K
  · simp [visitValue, hp v hv]
  let U := X ∩ border g {v}
  have h2 : (U.filter fun e => e ∈ L v).card = 2 := by
    rw [filter_mem_eq_inter, inter_comm]
    exact hL v hv
  have hz : (∑ e ∈ U, if e ∈ L v then p.1 v - p.2 v else 0) = 0 := by
    rw [← sum_filter, sum_const, h2, two_smul, zmod_two_double]
  rw [← sub_eq_zero, ← sum_sub_distrib, ← hz]
  refine sum_congr rfl fun e _ => ?_
  simp [visitValue, ite_sub]

#print axioms visit_sum

/-!
# Visit numbers at vertices

When you replace one edge at a vertex, each vertex in the complement of `K` keeps two edges.
When each vertex in the complement of `K` has four edges in `X`, a selection of two edges is possible.
-/

omit [Fintype V] in
theorem switch_count (K : Finset V) (X : Finset E) (L : V → Finset E)
    (hL : ∀ v ∉ K, (L v ∩ (X ∩ border g {v})).card = 2)
    (x y : E) (v : V)
    (hx : x ∈ L v ∩ (X ∩ border g {v})) (hy : y ∈ X ∩ border g {v}) (hyn : y ∉ L v) :
    ∀ u ∉ K, (switchVisit L v x y u ∩ (X ∩ border g {u})).card = 2 := by
  intro u hu
  by_cases huv : u = v
  · subst huv
    have hny : y ∉ (L u ∩ (X ∩ border g {u})).erase x := fun h =>
      hyn (mem_inter.mp (mem_of_mem_erase h)).1
    rw [switchVisit, Function.update_self, insert_inter_of_mem hy, erase_inter,
      card_insert_of_not_mem hny, card_erase_of_mem hx, hL u hu]
  · simp [switchVisit, huv, hL u hu]

omit [Fintype V] in
theorem start_visits (K : Finset V) (X : Finset E) (h4 : ∀ v ∉ K, (X ∩ border g {v}).card = 4) :
    ∃ L : V → Finset E, ∀ v ∉ K, (L v ∩ (X ∩ border g {v})).card = 2 := by
  have hex : ∀ v : V, ∃ S : Finset E, v ∉ K → S ⊆ X ∩ border g {v} ∧ S.card = 2 := by
    intro v
    by_cases hv : v ∉ K
    · obtain ⟨S, hS, hc⟩ := exists_subset_card_eq
        (show 2 ≤ (X ∩ border g {v}).card by rw [h4 v hv]; decide)
      exact ⟨S, fun _ => ⟨hS, hc⟩⟩
    · exact ⟨∅, fun h => (hv h).elim⟩
  choose L hL using hex
  refine ⟨L, fun v hv => ?_⟩
  rw [inter_eq_left.mpr (hL v hv).1, (hL v hv).2]

#print axioms switch_count
#print axioms start_visits

/-!
# Equal values after a visit exchange

The pair `p` follows the initial visits and has different values at `v`.
The pair `q` follows the visits after the exchange of `x` and `y` at `v`.
Then `q` has equal values at `v` and follows the initial visits.
-/

omit [Fintype V] [DecidableEq V] [Fintype E] in
private lemma visitValue_mul (L : V → Finset E) (p q : (V → ZMod 2) × (V → ZMod 2))
    (e : E) (u : V) :
    visitValue L (p.1 * q.1, p.2 * q.2) e u = visitValue L p e u * visitValue L q e u := by
  by_cases h : e ∈ L u <;> simp [visitValue, h]

omit [Fintype V] in
private lemma switch_border_term (L : V → Finset E) (x y e : E) (v : V)
    (he : e ∈ border g {v})
    (p q : (V → ZMod 2) × (V → ZMod 2))
    (hp : visitValue L p e (g e).1 = visitValue L p e (g e).2)
    (hq : visitValue (switchVisit L v x y) q e (g e).1 =
      visitValue (switchVisit L v x y) q e (g e).2) :
    visitValue L (p.1 * q.1, p.2 * q.2) e (g e).1 +
      visitValue L (p.1 * q.1, p.2 * q.2) e (g e).2 =
    visitValue L p e v * (visitValue L q e v + visitValue (switchVisit L v x y) q e v) := by
  rw [visitValue_mul, visitValue_mul]
  rw [mem_border, mem_singleton, mem_singleton] at he
  by_cases h1 : (g e).1 = v
  · have h2 : (g e).2 ≠ v := fun h => he (iff_of_true h1 h)
    have hq2 : visitValue L q e (g e).2 = visitValue (switchVisit L v x y) q e v := by
      rw [h1] at hq
      rw [hq]
      simp [visitValue, switchVisit, Function.update_of_ne h2]
    rw [← hp, h1, hq2]
    ring
  · have h2 : (g e).2 = v := by_contra fun h => he (iff_of_false h1 h)
    have hq1 : visitValue L q e (g e).1 = visitValue (switchVisit L v x y) q e v := by
      rw [h2] at hq
      rw [← hq]
      simp [visitValue, switchVisit, Function.update_of_ne h1]
    rw [hp, h2, hq1]
    ring

/-- Show that `q` follows the initial visits and has equal values at `v`. -/
theorem swap_merges (K : Finset V) (X : Finset E) (L : V → Finset E)
    (he : EvenState g X) (hL : ∀ v ∉ K, (L v ∩ (X ∩ border g {v})).card = 2)
    (x y : E) (v : V)
    (hx : x ∈ L v ∩ (X ∩ border g {v})) (hy : y ∈ X ∩ border g {v}) (hyn : y ∉ L v)
    (p q : (V → ZMod 2) × (V → ZMod 2)) (hp : alongVisits g K X L p)
    (hd : p.1 v ≠ p.2 v)
    (hq : alongVisits g K X (switchVisit L v x y) q) :
    alongVisits g K X L q ∧ q.1 v = q.2 v := by
  let L' := switchVisit L v x y
  let w : (V → ZMod 2) × (V → ZMod 2) := (p.1 * q.1, p.2 * q.2)
  obtain ⟨hxL, hxX, hxb⟩ := by simpa only [mem_inter] using hx
  obtain ⟨hyX, hyb⟩ := mem_inter.mp hy
  have hxy : x ≠ y := fun h => hyn (h ▸ hxL)
  have hwK : ∀ u ∈ K, w.1 u = w.2 u := fun u hu => by
    simp only [w, Pi.mul_apply, hp.1 u hu, hq.1 u hu]
  have hsum := visit_sum K X L he hL w hwK
  have hsub : ({x, y} : Finset E) ⊆ X := by
    intro e he_pair
    simp only [mem_insert, mem_singleton] at he_pair
    rcases he_pair with rfl | rfl <;> assumption
  have hzero : ∀ e ∈ X, e ∉ ({x, y} : Finset E) →
      visitValue L w e (g e).1 + visitValue L w e (g e).2 = 0 := by
    intro e heX hne
    simp only [mem_insert, mem_singleton, not_or] at hne
    have hL' (u : V) : e ∈ L' u ↔ e ∈ L u := by
      by_cases hu : u = v
      · subst hu
        simp [L', switchVisit, hne.1, hne.2]
      · simp [L', switchVisit, Function.update_of_ne hu]
    have hq_eq : visitValue L q e (g e).1 = visitValue L q e (g e).2 := by
      have h1 : visitValue L q e (g e).1 = visitValue L' q e (g e).1 := by
        simp [visitValue, hL']
      have h2 : visitValue L q e (g e).2 = visitValue L' q e (g e).2 := by
        simp [visitValue, hL']
      rw [h1, h2]
      exact hq.2 e heX
    rw [visitValue_mul, visitValue_mul, hp.2 e heX, hq_eq]
    exact zmod_two_double _
  rw [← sum_subset hsub hzero, sum_pair hxy] at hsum
  have htx : visitValue L w x (g x).1 + visitValue L w x (g x).2 =
      p.1 v * (q.1 v + q.2 v) := by
    rw [switch_border_term L x y x v hxb p q (hp.2 x hxX) (hq.2 x hxX)]
    simp [visitValue, switchVisit, hxL, hxy]
  have hty : visitValue L w y (g y).1 + visitValue L w y (g y).2 =
      p.2 v * (q.2 v + q.1 v) := by
    rw [switch_border_term L x y y v hyb p q (hp.2 y hyX) (hq.2 y hyX)]
    simp [visitValue, switchVisit, hyn]
  rw [htx, hty] at hsum
  have hprod : (p.1 v + p.2 v) * (q.1 v + q.2 v) = 0 := by
    linear_combination hsum
  have hadd : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b h => by
    rw [← add_zero a, ← zmod_two_double b, ← add_assoc, h, zero_add]
  have hne : p.1 v + p.2 v ≠ 0 := mt (hadd _ _) hd
  have hqv : q.1 v = q.2 v := hadd _ _ ((mul_eq_zero.mp hprod).resolve_left hne)
  have hval (e : E) (u : V) : visitValue L q e u = visitValue L' q e u := by
    by_cases hu : u = v
    · subst hu
      simp [visitValue, hqv]
    · simp [visitValue, L', switchVisit, Function.update_of_ne hu]
  exact ⟨⟨hq.1, fun e heX => by rw [hval, hval]; exact hq.2 e heX⟩, hqv⟩

#print axioms swap_merges

/-- Select visits that force a common value for each admissible pair of maps. -/
theorem choose_visits (K : Finset V) (X : Finset E)
    (he : EvenState g X) (hc : Connected g X)
    (h4 : ∀ v ∉ K, (X ∩ border g {v}).card = 4) :
    ∃ L : V → Finset E, (∀ v ∉ K, (L v ∩ (X ∩ border g {v})).card = 2) ∧
      ∀ p : (V → ZMod 2) × (V → ZMod 2), alongVisits g K X L p → ∀ u v, p.1 u = p.2 v := by
  classical
  let S := univ.filter fun L : V → Finset E => ∀ v ∉ K, (L v ∩ (X ∩ border g {v})).card = 2
  let W := fun L => univ.filter (alongVisits g K X L)
  obtain ⟨L₀, h₀⟩ := start_visits K X h4
  have hne : S.Nonempty := ⟨L₀, mem_filter.mpr ⟨mem_univ _, h₀⟩⟩
  obtain ⟨L, hS, hmin⟩ := exists_min_image S (fun L => (W L).card) hne
  have hL := (mem_filter.mp hS).2
  refine ⟨L, hL, fun p hp => ?_⟩
  have heq (v : V) : p.1 v = p.2 v := by
    by_contra hd
    have hv : v ∉ K := fun hvK => hd (hp.1 v hvK)
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hL v hv]; decide :
      0 < (L v ∩ (X ∩ border g {v})).card)
    have hnot : ¬ X ∩ border g {v} ⊆ L v := by
      intro h
      have hh := hL v hv
      rw [inter_eq_right.mpr h, h4 v hv] at hh
      contradiction
    obtain ⟨y, hy, hyn⟩ := not_subset.mp hnot
    let L' := switchVisit L v x y
    have hs : L' ∈ S :=
      mem_filter.mpr ⟨mem_univ _, switch_count K X L hL x y v hx hy hyn⟩
    have hm (q) (hq : q ∈ W L') :=
      swap_merges K X L he hL x y v hx hy hyn p q hp hd (mem_filter.mp hq).2
    have hlt : W L' ⊂ W L := by
      refine ⟨fun q hq => mem_filter.mpr ⟨mem_univ _, (hm q hq).1⟩, ?_⟩
      exact fun h => hd (hm p (h (mem_filter.mpr ⟨mem_univ _, hp⟩))).2
    exact not_le_of_gt (card_lt_card hlt) (hmin L' hs)
  intro u v
  have hh (e) (heX : e ∈ X) : p.2 (g e).1 = p.2 (g e).2 := by
    simpa only [visitValue, heq, ite_self] using hp.2 e heX
  have h := hc (fun w => decide (p.2 w = p.2 u)) (fun e heX => by dsimp only; rw [hh e heX]) u v
  simp at h
  exact (heq u).trans h.symm

#print axioms choose_visits


end
end RailBridge.Uniform
