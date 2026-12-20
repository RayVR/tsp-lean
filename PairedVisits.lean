import LocalVisits

/-!
# Align visit selections on bridges

Each edge in `inside g Kᶜ` is a bridge.
A `Bool` map on vertices can cut each subset of these edges.
Change the map on one side of each bridge where the two endpoints do not agree.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private lemma cut_subset {F : Finset E}
    (hforest : ∀ e ∈ F, ∃ U : Finset V, F ∩ border g U = {e})
    {S : Finset E} (hS : S ⊆ F) :
    ∃ s : V → Bool, ∀ e ∈ F, (s (g e).1 ≠ s (g e).2) ↔ e ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => false, fun _ _ => by simp⟩
  | @insert a S' ha ih =>
    obtain ⟨s, hs⟩ := ih (Subset.trans (subset_insert a S') hS)
    obtain ⟨U, hU⟩ := hforest a (hS (mem_insert_self a S'))
    refine ⟨fun v => xor (s v) (decide (v ∈ U)), fun e heF => ?_⟩
    have hcut : ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) ↔ e = a := by
      simpa [heF] using show e ∈ F ∩ border g U ↔ e ∈ ({a} : Finset E) by rw [hU]
    have hprev := hs e heF
    by_cases h1 : (g e).1 ∈ U <;> by_cases h2 : (g e).2 ∈ U <;>
      cases hs1 : s (g e).1 <;> cases hs2 : s (g e).2 <;> simp_all

/-- Align the visit selections on each edge in `inside g Kᶜ`. -/
theorem align_visits (K : Finset V) (L : V → Finset E)
    (hforest : ∀ e ∈ inside g Kᶜ, ∃ U : Finset V, inside g Kᶜ ∩ border g U = {e}) :
    ∃ s : V → Bool, ∀ e ∈ inside g Kᶜ,
      ((e ∈ L (g e).1 ↔ s (g e).1 = true) ↔ (e ∈ L (g e).2 ↔ s (g e).2 = true)) := by
  let S : Finset E := (inside g Kᶜ).filter fun e => ¬ (e ∈ L (g e).1 ↔ e ∈ L (g e).2)
  obtain ⟨s, hs⟩ := cut_subset hforest (S := S) (filter_subset _ _)
  refine ⟨s, fun e he => ?_⟩
  have hm : (s (g e).1 ≠ s (g e).2) ↔ ¬ (e ∈ L (g e).1 ↔ e ∈ L (g e).2) := by
    simpa [S, he] using hs e he
  by_cases h1 : e ∈ L (g e).1 <;> by_cases h2 : e ∈ L (g e).2 <;>
    cases hs1 : s (g e).1 <;> cases hs2 : s (g e).2 <;> simp_all

#print axioms align_visits

/-!
# Two edge colors from visits

Each vertex in the complement of `K` has four cut edges and two visit edges.
If the two endpoints of each edge in `inside g Kᶜ` agree, the choices give two edge colors.
-/

omit [Fintype V] [DecidableEq E] in
private lemma border_outside_mem {K : Finset V} {v : V} (hv : v ∉ K) {e : E}
    (he : e ∈ border g {v}) :
    ((g e).1 = v ∨ (g e).2 = v) ∧ e ∉ inside g K := by
  simp only [mem_border, mem_singleton, mem_inside] at he ⊢
  have hend : (g e).1 = v ∨ (g e).2 = v := by tauto
  refine ⟨hend, ?_⟩
  rintro ⟨h1, h2⟩
  rcases hend with h | h
  · exact hv (h ▸ h1)
  · exact hv (h ▸ h2)

/-- Divide the complement of `inside g K` into two edge colors from the visits. -/
theorem color_visits (K : Finset V) (L : V → Finset E) (s : V → Bool)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4)
    (hL : ∀ v ∉ K, (L v ∩ border g {v}).card = 2)
    (hs : ∀ e ∈ inside g Kᶜ,
      ((e ∈ L (g e).1 ↔ s (g e).1 = true) ↔ (e ∈ L (g e).2 ↔ s (g e).2 = true))) :
    ∃ R B : Finset E, Disjoint R (inside g K) ∧ Disjoint B (inside g K) ∧ Disjoint R B ∧
      R ∪ B = (inside g K)ᶜ ∧ (∀ u ∉ K, (R ∩ border g {u}).card = 2) ∧
      (∀ u ∉ K, (B ∩ border g {u}).card = 2) ∧
      (∀ v ∉ K, ∀ e ∈ border g {v}, (e ∈ R ↔ (e ∈ L v ↔ s v = true))) := by
  classical
  let F : Finset E := inside g K
  let R : Finset E :=
    Fᶜ.filter fun e => ∃ v ∉ K, ((g e).1 = v ∨ (g e).2 = v) ∧ (e ∈ L v ↔ s v = true)
  let B : Finset E := Fᶜ \ R
  have hRF : Disjoint R F := disjoint_compl_left.mono_left (filter_subset _ _)
  have hBF : Disjoint B F := disjoint_compl_left.mono_left sdiff_subset
  have hRB : Disjoint R B := disjoint_sdiff
  have hunion : R ∪ B = Fᶜ := union_sdiff_of_subset (filter_subset _ _)
  have hmemR : ∀ v ∉ K, ∀ e ∈ border g {v}, (e ∈ R ↔ (e ∈ L v ↔ s v = true)) := by
    intro v hv e he
    obtain ⟨hend, heF⟩ := border_outside_mem hv he
    simp only [R, F, mem_filter, mem_compl, heF, not_false_eq_true, true_and]
    constructor
    · rintro ⟨u, hu, heu, hLu⟩
      rcases hend with h1v | h2v <;> rcases heu with h1u | h2u
      · rw [← h1v, h1u]; exact hLu
      · have heK : e ∈ inside g Kᶜ :=
          mem_inside.mpr ⟨mem_compl.mpr (h1v ▸ hv), mem_compl.mpr (h2u ▸ hu)⟩
        have hiff := hs e heK
        rw [h1v, h2u] at hiff
        exact hiff.mpr hLu
      · have heK : e ∈ inside g Kᶜ :=
          mem_inside.mpr ⟨mem_compl.mpr (h1u ▸ hu), mem_compl.mpr (h2v ▸ hv)⟩
        have hiff := hs e heK
        rw [h1u, h2v] at hiff
        exact hiff.mp hLu
      · rw [← h2v, h2u]; exact hLu
    · intro hLv
      exact ⟨v, hv, hend, hLv⟩
  have hRdeg : ∀ u ∉ K, (R ∩ border g {u}).card = 2 := by
    intro u hu
    cases hsu : s u with
    | true =>
      have heq : R ∩ border g {u} = L u ∩ border g {u} := by
        ext e
        simp only [mem_inter]
        exact ⟨fun ⟨hR, hb⟩ => ⟨by simpa [hsu] using (hmemR u hu e hb).mp hR, hb⟩,
          fun ⟨hLu, hb⟩ => ⟨(hmemR u hu e hb).mpr (by simpa [hsu] using hLu), hb⟩⟩
      rw [heq, hL u hu]
    | false =>
      have heq : R ∩ border g {u} = border g {u} \ (L u ∩ border g {u}) := by
        ext e
        simp only [mem_inter, mem_sdiff]
        constructor
        · rintro ⟨hR, hb⟩
          refine ⟨hb, fun ⟨hLu, _⟩ => ?_⟩
          have := (hmemR u hu e hb).mp hR
          simp [hsu, hLu] at this
        · rintro ⟨hb, hnot⟩
          refine ⟨(hmemR u hu e hb).mpr ?_, hb⟩
          simpa [hsu] using fun hLu => hnot ⟨hLu, hb⟩
      rw [heq, card_sdiff inter_subset_right, h4 u hu, hL u hu]
  have hBdeg : ∀ u ∉ K, (B ∩ border g {u}).card = 2 := by
    intro u hu
    have heq : B ∩ border g {u} = border g {u} \ (R ∩ border g {u}) := by
      ext e
      simp only [B, mem_inter, mem_sdiff, mem_compl]
      constructor
      · rintro ⟨⟨_, heR⟩, hb⟩
        exact ⟨hb, fun ⟨hR, _⟩ => heR hR⟩
      · rintro ⟨hb, hnot⟩
        exact ⟨⟨(border_outside_mem hu hb).2, fun hR => hnot ⟨hR, hb⟩⟩, hb⟩
    rw [heq, card_sdiff inter_subset_right, h4 u hu, hRdeg u hu]
  exact ⟨R, B, hRF, hBF, hRB, hunion, hRdeg, hBdeg, hmemR⟩

#print axioms color_visits

/-- The maps agree on the core. Each map is constant along each edge of its color. -/
def follows (g : E → V × V) (K : Finset V) (R B A : Finset E)
    (p : (V → ZMod 2) × (V → ZMod 2)) : Prop :=
  (∀ v ∈ K, p.1 v = p.2 v) ∧
  (∀ e ∈ R, p.1 (g e).1 = p.1 (g e).2) ∧
  (∀ e ∈ B, p.2 (g e).1 = p.2 (g e).2) ∧
  (∀ e ∈ A, p.1 (g e).1 = p.1 (g e).2)

/-!
# Constant maps from visit sets

At each vertex not in `K`, `s` selects the visit set `L` for `R` or for `B`.
A pair of maps that obeys `follows` gives a pair of maps that obeys `alongVisits`.
If each pair that obeys `alongVisits` has equal values, then the initial pair has equal values.
-/

omit [Fintype V] [DecidableEq E] in
private lemma mem_border_endpoints {e : E} (hne : (g e).1 ≠ (g e).2) :
    e ∈ border g {(g e).1} ∧ e ∈ border g {(g e).2} := by
  simp [mem_border, hne, hne.symm]

omit [Fintype V] in
private lemma visitValue_aligned {K : Finset V} {R : Finset E} {L : V → Finset E} {s : V → Bool}
    {p : (V → ZMod 2) × (V → ZMod 2)}
    (hK : ∀ v ∈ K, p.1 v = p.2 v)
    (hall : ∀ v ∉ K, ∀ e ∈ border g {v}, (e ∈ R ↔ (e ∈ L v ↔ s v = true)))
    {e : E} {v : V} (hb : e ∈ border g {v}) :
    visitValue L
      (fun w => if s w = true then p.1 w else p.2 w,
       fun w => if s w = true then p.2 w else p.1 w) e v =
    if e ∈ R then p.1 v else p.2 v := by
  by_cases hv : v ∈ K
  · simp [visitValue, hK v hv]
  · have hiff := hall v hv e hb
    unfold visitValue
    by_cases hL : e ∈ L v <;> by_cases hs : s v = true <;> simp [hiff, hL, hs]

omit [Fintype V] in
/-- Show that a pair of maps that obeys `follows` has equal values at all vertices. -/
theorem aligned_constant (K : Finset V) (A R B : Finset E) (L : V → Finset E) (s : V → Bool)
    (hA : A ⊆ inside g K)
    (hloop : ∀ e ∈ (inside g K)ᶜ, (g e).1 ≠ (g e).2)
    (hRB : Disjoint R B) (hU : R ∪ B = (inside g K)ᶜ)
    (hall : ∀ v ∉ K, ∀ e ∈ border g {v}, (e ∈ R ↔ (e ∈ L v ↔ s v = true)))
    (hj : ∀ p : (V → ZMod 2) × (V → ZMod 2), alongVisits g K ((inside g K)ᶜ ∪ A) L p → ∀ u v, p.1 u = p.2 v)
    (p : (V → ZMod 2) × (V → ZMod 2)) (hp : follows g K R B A p) :
    ∀ u v, p.1 u = p.2 v := by
  let q : (V → ZMod 2) × (V → ZMod 2) :=
    (fun v => if s v = true then p.1 v else p.2 v,
     fun v => if s v = true then p.2 v else p.1 v)
  have hq : alongVisits g K ((inside g K)ᶜ ∪ A) L q := by
    refine ⟨fun v hv => by simp [q, hp.1 v hv], fun e he => ?_⟩
    rcases mem_union.mp he with heC | heA
    · obtain ⟨hb1, hb2⟩ := mem_border_endpoints (hloop e heC)
      rw [visitValue_aligned hp.1 hall hb1, visitValue_aligned hp.1 hall hb2]
      rcases mem_union.mp (hU.symm ▸ heC) with heR | heB
      · simpa [heR] using hp.2.1 e heR
      · have heR : e ∉ R := disjoint_right.mp hRB heB
        simpa [heR] using hp.2.2.1 e heB
    · obtain ⟨h1K, h2K⟩ := mem_inside.mp (hA heA)
      simp only [visitValue, q, hp.1 _ h1K, hp.1 _ h2K, ite_self]
      rw [← hp.1 _ h1K, ← hp.1 _ h2K]
      exact hp.2.2.2 e heA
  have hconst := hj q hq
  intro u v
  have h1 := hconst u u
  have h2 := hconst u v
  have h3 := hconst v v
  cases hsu : s u <;> cases hsv : s v <;>
    simp only [q, hsu, hsv, ↓reduceIte, Bool.false_eq_true] at h1 h2 h3
  · exact h1.symm.trans (h2.trans h3.symm)
  · exact h1.symm.trans h2
  · exact h2.trans h3.symm
  · exact h2

#print axioms aligned_constant

theorem outside_distinct (K : Finset V)
    (hforest : ∀ e ∈ inside g Kᶜ, ∃ U : Finset V, inside g Kᶜ ∩ border g U = {e}) :
    ∀ e ∈ (inside g K)ᶜ, (g e).1 ≠ (g e).2 := by
  intro e he h
  have hu : e ∈ inside g Kᶜ := by
    simpa [mem_inside, h] using he
  obtain ⟨U, hU⟩ := hforest e hu
  have hh : e ∈ inside g Kᶜ ∩ border g U := by rw [hU]; simp
  simpa [mem_border, h] using (mem_inter.mp hh).2

/-- Give each vertex outside the core two visits. Use one color for each visit.
An edge between two such vertices has the same color at the two ends. -/
theorem paired_visits (K : Finset V) (A : Finset E)
    (hA : A ⊆ inside g K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4)
    (hforest : ∀ e ∈ inside g Kᶜ, ∃ U : Finset V, inside g Kᶜ ∩ border g U = {e})
    (he : EvenState g ((inside g K)ᶜ ∪ A))
    (hc : Connected g ((inside g K)ᶜ ∪ A)) :
    ∃ R B : Finset E, Disjoint R (inside g K) ∧ Disjoint B (inside g K) ∧ Disjoint R B ∧
    R ∪ B = (inside g K)ᶜ ∧ (∀ u ∉ K, (R ∩ border g {u}).card = 2) ∧
    (∀ u ∉ K, (B ∩ border g {u}).card = 2) ∧
    ∀ p : (V → ZMod 2) × (V → ZMod 2), follows g K R B A p → ∀ u v, p.1 u = p.2 v := by
  let X := (inside g K)ᶜ ∪ A
  have hX (v : V) (hv : v ∉ K) : X ∩ border g {v} = border g {v} := by
    refine inter_eq_right.mpr fun e he => mem_union.mpr (.inl (mem_compl.mpr ?_))
    intro hi
    obtain ⟨hu, hw⟩ := mem_inside.mp hi
    have h1 : (g e).1 ≠ v := fun h => hv (h ▸ hu)
    have h2 : (g e).2 ≠ v := fun h => hv (h ▸ hw)
    simp [mem_border, h1, h2] at he
  obtain ⟨L, hL, hj⟩ := choose_visits K X he hc fun v hv => by rw [hX v hv, h4 v hv]
  obtain ⟨s, hs⟩ := align_visits K L hforest
  obtain ⟨R, B, hRF, hBF, hRB, hU, hr, hb, hall⟩ :=
    color_visits K L s h4 (fun v hv => by rw [← hX v hv]; exact hL v hv) hs
  exact ⟨R, B, hRF, hBF, hRB, hU, hr, hb,
    aligned_constant K A R B L s hA (outside_distinct K hforest) hRB hU hall hj⟩

#print axioms paired_visits

/-!
# Connected edge sets

If each pair of maps that obeys `follows g K R B A` has equal values at all vertices,
then `R ∪ F` and `B ∪ F` connect all vertices.
-/

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Show that `R ∪ F` and `B ∪ F` connect all vertices. -/
theorem follows_connected (K : Finset V) (hne : K.Nonempty) (R B A F : Finset E) (hA : A ⊆ F)
    (hfree : ∀ f : V → Bool, (∀ e ∈ F, f (g e).1 = f (g e).2) →
      ∀ u ∈ K, ∀ v ∈ K, f u = f v)
    (hj : ∀ p : (V → ZMod 2) × (V → ZMod 2), follows g K R B A p → ∀ u v, p.1 u = p.2 v) :
    Connected g (R ∪ F) ∧ Connected g (B ∪ F) := by
  obtain ⟨r, hr⟩ := hne
  have eq_of_ind : ∀ {f : V → Bool} {u : V},
      (if f u = f r then (1 : ZMod 2) else 0) = 1 → f u = f r := by
    intro f u h
    split_ifs at h with h'
    · exact h'
    · exact absurd h zero_ne_one
  constructor
  · intro f hf u v
    have hfF : ∀ e ∈ F, f (g e).1 = f (g e).2 := fun e he => hf e (mem_union_right R he)
    have hK : ∀ w ∈ K, f w = f r := fun w hw => hfree f hfF w hw r hr
    let p : (V → ZMod 2) × (V → ZMod 2) := (fun w => if f w = f r then 1 else 0, fun _ => 1)
    have hp : follows g K R B A p :=
      ⟨fun w hw => by simp [p, hK w hw],
       fun e he => by simp [p, hf e (mem_union_left F he)],
       fun _ _ => rfl,
       fun e he => by simp [p, hfF e (hA he)]⟩
    exact (eq_of_ind (hj p hp u r)).trans (eq_of_ind (hj p hp v r)).symm
  · intro f hf u v
    have hfF : ∀ e ∈ F, f (g e).1 = f (g e).2 := fun e he => hf e (mem_union_right B he)
    have hK : ∀ w ∈ K, f w = f r := fun w hw => hfree f hfF w hw r hr
    let p : (V → ZMod 2) × (V → ZMod 2) := (fun _ => 1, fun w => if f w = f r then 1 else 0)
    have hp : follows g K R B A p :=
      ⟨fun w hw => by simp [p, hK w hw],
       fun _ _ => rfl,
       fun e he => by simp [p, hf e (mem_union_left F he)],
       fun _ _ => rfl⟩
    exact (eq_of_ind (hj p hp r u).symm).trans (eq_of_ind (hj p hp r v).symm).symm

#print axioms follows_connected

/-!
# Saturated ports on a core cut

Take a proper nonempty subset of `K` that is a union of parts in each color partition.
Its cut has an edge of `A`.
If no edge of `A` is in the cut, the two indicator maps agree on `K` and obey the edge conditions.
The first map then has value `1` and value `0` on `K`.
This is not possible because the map is constant.
-/

omit [Fintype V] [DecidableEq E] in
/-- Show that `A` has an edge in the cut of `U`. -/
theorem saturated_ports (K : Finset V) (R B A : Finset E)
    (ha : A ⊆ inside g K)
    (hjoin : ∀ p : (V → ZMod 2) × (V → ZMod 2), follows g K R B A p → ∀ u v, p.1 u = p.2 v)
    (f : Fin 3 → V → V)
    (h0 : ∀ e ∈ R, f 0 (g e).1 = f 0 (g e).2)
    (h1 : ∀ e ∈ B, f 1 (g e).1 = f 1 (g e).2)
    (U : Finset V) (hn : U.Nonempty) (hu : U ⊂ K)
    (hu0 : ∀ x ∈ U, ∀ y ∈ K, f 0 x = f 0 y → y ∈ U)
    (hu1 : ∀ x ∈ U, ∀ y ∈ K, f 1 x = f 1 y → y ∈ U) :
    ¬ Disjoint A (border g U) := by
  intro hdisj
  have hχ (φ : V → V) (hφ : ∀ x ∈ U, ∀ y ∈ K, φ x = φ y → y ∈ U) :
      ∀ v ∈ K, (if φ v ∈ U.image φ then (1 : ZMod 2) else 0) = if v ∈ U then 1 else 0 := by
    intro v hvK
    refine if_congr ⟨fun h => ?_, mem_image_of_mem φ⟩ rfl rfl
    obtain ⟨x, hxU, hfx⟩ := mem_image.mp h
    exact hφ x hxU v hvK hfx
  let p : (V → ZMod 2) × (V → ZMod 2) :=
    (fun v => if f 0 v ∈ U.image (f 0) then 1 else 0,
     fun v => if f 1 v ∈ U.image (f 1) then 1 else 0)
  have hχ0 : ∀ v ∈ K, p.1 v = if v ∈ U then 1 else 0 := hχ (f 0) hu0
  have hχ1 : ∀ v ∈ K, p.2 v = if v ∈ U then 1 else 0 := hχ (f 1) hu1
  have hp : follows g K R B A p := by
    refine ⟨fun v hvK => (hχ0 v hvK).trans (hχ1 v hvK).symm,
      fun e heR => by simp [p, h0 e heR],
      fun e heB => by simp [p, h1 e heB],
      fun e heA => ?_⟩
    obtain ⟨h1K, h2K⟩ := mem_inside.mp (ha heA)
    have hnb : e ∉ border g U := disjoint_left.mp hdisj heA
    have hiff : (g e).1 ∈ U ↔ (g e).2 ∈ U := not_not.mp (mt mem_border.mpr hnb)
    rw [hχ0 _ h1K, hχ0 _ h2K]
    exact if_congr hiff rfl rfl
  obtain ⟨u, huU⟩ := hn
  obtain ⟨v, hvK, hvU⟩ := exists_of_ssubset hu
  have hconst := (hjoin p hp u v).trans (hjoin p hp v v).symm
  rw [hχ0 u (hu.subset huU), hχ0 v hvK, if_pos huU, if_neg hvU] at hconst
  exact one_ne_zero hconst

#print axioms saturated_ports


end
end RailBridge.Uniform
