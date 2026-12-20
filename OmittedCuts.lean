import FourComplements
import JointRank
import PairedVisits

/-!
# Tests on cuts with no edge of `Xᶜ`

The initial walk omits an even edge set.
An edge of this set has two free copies.
Each cut with such an edge passes the test.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X : Finset E}

/-- Use the rank of three maps to divide the spare edges into two connected even sets. -/
theorem paired_extension (K : Finset V) (hne : K.Nonempty) (A : Finset E)
    (hA : A ⊆ inside g K)
    (hforest : ∀ e ∈ inside g Kᶜ, ∃ U : Finset V, inside g Kᶜ ∩ border g U = {e})
    (h4 : ∀ v ∉ K, (border g {v}).card = 4)
    (he : EvenState g univ)
    (heX : EvenState g ((inside g K)ᶜ ∪ A))
    (hcX : Connected g ((inside g K)ᶜ ∪ A))
    (hf : ∀ U : Finset V, U.Nonempty → U ⊂ K → 0 < (inside g K ∩ border g U).card)
    (a : V → ℕ) (ha : ∑ v ∈ K, a v ≤ 3)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      ((inside g K ∩ border g U).card = 4 ∧ Disjoint A (border g U)) ∨
      5 ≤ (inside g K ∩ border g U).card + 2 * ∑ v ∈ U, a v) :
    ∃ Y : Finset E, Connected g Y ∧ EvenState g Y ∧ Connected g Yᶜ ∧ EvenState g Yᶜ := by
  obtain ⟨R, B, hRF, hBF, hRB, hE, hr, -, hj⟩ := paired_visits K A hA h4 hforest heX hcX
  let F := inside g K
  have hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K := fun _ h => mem_inside.mp h
  have hfree := core_constant K F hs hf
  have hpar := port_parity K R hr
  have hall : R ∪ B ∪ F = univ := by rw [hE, union_comm]; exact union_compl F
  have hrank : ∀ f : Fin 3 → V → V,
      (∀ e ∈ R, f 0 (g e).1 = f 0 (g e).2) →
      (∀ e ∈ B, f 1 (g e).1 = f 1 (g e).2) →
      (∑ i, ((K.image (f i)).card - 1)) ≤
        (F.filter fun e => (fun i => f i (g e).1) ≠ fun i => f i (g e).2).card := by
    intro f h0 h1
    refine covered_classes K hne F A hs hA f a ha hcut ?_
    intro U hn hu hu0 hu1
    exact ⟨saturated_even K F R B hs hRF hBF hRB hall he hpar f h0 h1 U hu0 hu1,
      saturated_ports K R B A hA hj f h0 h1 U hn hu hu0 hu1⟩
  obtain ⟨hR, hB⟩ := follows_connected K hne R B A F hA hfree hj
  obtain ⟨r, hrK⟩ := hne
  obtain ⟨Y, -, -, hy⟩ := rank_extension K F R B r hrK hs hR hB hRF hBF hRB he hpar hfree hrank
  exact ⟨Y, hy⟩

#print axioms paired_extension

/-!
# Lifted walk in the spare graph

The set `Y` is the image of `X` in the first summand.
Each edge in `Yᶜ` has its two endpoints in `K`.
The set `Y` is even and connected in the spare graph.
-/

omit [Fintype V] in
/-- Show that `Y` contains the complement of `inside h K`, is even and is connected. -/
theorem lifted_walk (K : Finset V) (hcov : Xᶜ ⊆ inside g K)
    (he : EvenState g X) (hc : Connected g X) :
    let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
    let Y : Finset (E ⊕ ↥(Xᶜ : Finset E)) := X.image Sum.inl
    (inside h K)ᶜ ∪ (inside h K ∩ Y) = Y ∧ EvenState h Y ∧ Connected h Y := by
  intro h Y
  have hsub : (inside h K)ᶜ ⊆ Y := by
    intro z hz
    cases z with
    | inl e =>
      simp only [mem_compl, mem_inside, h, Sum.elim_inl] at hz
      exact mem_image_of_mem _ (by_contra fun heX => hz (mem_inside.mp (hcov (mem_compl.mpr heX))))
    | inr e =>
      simp only [mem_compl, mem_inside, h, Sum.elim_inr] at hz
      exact (hz (mem_inside.mp (hcov e.2))).elim
  refine ⟨?_, ?_, ?_⟩
  · ext z
    by_cases hz : z ∈ inside h K
    · simp [hz]
    · simp [hz, hsub (mem_compl.mpr hz)]
  · intro f
    rw [sum_image Sum.inl_injective.injOn]
    exact he f
  · exact fun f hf => hc f fun e heX => hf (Sum.inl e) (mem_image_of_mem _ heX)

#print axioms lifted_walk


/-!
# Cut limits in the spare graph

Each edge in `Xᶜ` is in `inside g K`, and `Xᶜ` is an even edge set.
The spare graph `h` adds one copy of each edge in `Xᶜ`.
For each subset `U ⊂ K` that is not empty, the cut `Xᶜ ∩ border g U` has an even number of edges.
Thus each cut in `h` has 4 edges with no edge in `Y`, or its number of edges plus `2 * ∑ v ∈ U, a v` is 5 or more.
-/

omit [Fintype V] in
/-- Give the cut limit in the spare graph `h` for each subset `U ⊂ K` that is not empty. -/
theorem lifted_cuts (K : Finset V) (hcov : Xᶜ ⊆ inside g K)
    (he : EvenState g Xᶜ) (b : ℕ) (hb : b ≤ 5) (a : V → ℕ)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K → Disjoint Xᶜ (border g U) →
      b ≤ (inside g K ∩ border g U).card + 2 * ∑ v ∈ U, a v) :
    let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
    let Y : Finset (E ⊕ ↥(Xᶜ : Finset E)) := X.image Sum.inl
    ∀ U : Finset V, U.Nonempty → U ⊂ K →
      ((inside h K ∩ border h U).card = 4 ∧ Disjoint (inside h K ∩ Y) (border h U)) ∨
      b ≤ (inside h K ∩ border h U).card + 2 * ∑ v ∈ U, a v := by
  intro h Y U hn hU
  set d := (inside g K ∩ border g U).card
  set p := (X ∩ (inside g K ∩ border g U)).card
  set q := (Xᶜ ∩ border g U).card
  set c := (inside h K ∩ border h U).card
  have hsp : c + p = 2 * d := spare_inside K U
  have hsplit : p + q = d := by
    have hsub : Xᶜ ∩ (inside g K ∩ border g U) = Xᶜ ∩ border g U := by
      rw [← inter_assoc, inter_eq_left.mpr hcov]
    rw [show q = (Xᶜ ∩ (inside g K ∩ border g U)).card from congrArg card hsub.symm,
      ← card_union_of_disjoint (disjoint_compl_right.mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right, union_compl, univ_inter]
  obtain ⟨k, hk⟩ := even_inter_border he U
  by_cases hq : q = 0
  · right
    have hdisj : Disjoint Xᶜ (border g U) :=
      disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hq)
    have h5 := hcut U hn hU hdisj
    omega
  · by_cases h5 : b ≤ c + 2 * ∑ v ∈ U, a v
    · exact Or.inr h5
    · left
      refine ⟨by omega, ?_⟩
      have hp0 : X ∩ (inside g K ∩ border g U) = ∅ := card_eq_zero.mp (by omega : p = 0)
      rw [disjoint_left]
      intro e heI heB
      obtain ⟨hhi, heY⟩ := mem_inter.mp heI
      obtain ⟨x, hxX, rfl⟩ := mem_image.mp heY
      have hhi' := mem_inside.mp hhi
      have heB' := mem_border.mp heB
      have hx : x ∈ X ∩ (inside g K ∩ border g U) :=
        mem_inter.mpr ⟨hxX, mem_inter.mpr ⟨mem_inside.mpr hhi', mem_border.mpr heB'⟩⟩
      exact not_mem_empty x (hp0 ▸ hx)

#print axioms lifted_cuts


/-- Show that each edge of `inside h Kᶜ` has a cut with one edge when `Xᶜ ⊆ inside g K`. -/
theorem spare_forest (K : Finset V) (hcov : Xᶜ ⊆ inside g K)
    (hforest : ∀ e ∈ inside g Kᶜ, ∃ U : Finset V, inside g Kᶜ ∩ border g U = {e}) :
    let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
    ∀ e ∈ inside h Kᶜ, ∃ U : Finset V, inside h Kᶜ ∩ border h U = {e} := by
  intro h e he
  have hnr : ∀ z : ↥(Xᶜ : Finset E), Sum.inr z ∉ inside h Kᶜ := fun z hz =>
    (mem_compl.mp (mem_inside.mp hz).1) (mem_inside.mp (hcov z.2)).1
  cases e with
  | inr z => exact (hnr z he).elim
  | inl e =>
    obtain ⟨U, hU⟩ := hforest e (by simpa only [mem_inside, h, Sum.elim_inl] using he)
    refine ⟨U, ?_⟩
    ext z
    cases z with
    | inl z =>
      have hz := Finset.ext_iff.mp hU z
      simpa only [mem_inter, mem_inside, mem_border, mem_singleton, h, Sum.elim_inl,
        Sum.inl.injEq] using hz
    | inr z =>
      simp only [mem_inter, mem_singleton, reduceCtorEq, iff_false, not_and]
      exact fun hz _ => hnr z hz

#print axioms spare_forest
/-- Test only cuts with no edge of `Xᶜ`. -/
theorem omit_cut_walk [Nontrivial V] (r : V)
    (hc : Connected g X) (he : EvenState g X) (ho : EvenState g Xᶜ)
    (K : Finset V)
    (hforest : ∀ e ∈ inside g Kᶜ, ∃ U : Finset V, inside g Kᶜ ∩ border g U = {e})
    (h4 : ∀ v ∉ K, (border g {v}).card = 4 ∧ border g {v} ⊆ X) (hne : K.Nonempty)
    (a : V → ℕ) (ha : ∑ v ∈ K, a v ≤ 3)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K → Disjoint Xᶜ (border g U) →
      0 < (inside g K ∩ border g U).card ∧
      5 ≤ (inside g K ∩ border g U).card + 2 * ∑ v ∈ U, a v) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  have hcov : Xᶜ ⊆ inside g K := by
    intro e hec
    have hn := mem_compl.mp hec
    have hne' := outside_distinct K hforest e
    refine mem_inside.mpr ⟨?_, ?_⟩
    · by_contra h
      specialize hne' (mem_compl.mpr fun hi => h (mem_inside.mp hi).1)
      exact hn ((h4 _ h).2 (by simp [mem_border, Ne.symm hne']))
    · by_contra h
      specialize hne' (mem_compl.mpr fun hi => h (mem_inside.mp hi).2)
      exact hn ((h4 _ h).2 (by simp [mem_border, hne']))
  refine spare_completion r hc he K h4 ?_
  intro h hp hd
  have hI := spare_forest K hcov hforest
  let Y : Finset (E ⊕ ↥(Xᶜ : Finset E)) := X.image Sum.inl
  have hf (U : Finset V) (hn : U.Nonempty) (hu : U ⊂ K) :
      0 < (inside h K ∩ border h U).card := by
    have hpos : 0 < (inside g K ∩ border g U).card := by
      by_cases hdis : Disjoint Xᶜ (border g U)
      · exact (hcut U hn hu hdis).1
      · obtain ⟨e, hx, hy⟩ := not_disjoint_iff.mp hdis
        exact card_pos.mpr ⟨e, mem_inter.mpr ⟨hcov hx, hy⟩⟩
    have hs : (inside h K ∩ border h U).card + (X ∩ (inside g K ∩ border g U)).card =
        2 * (inside g K ∩ border g U).card := spare_inside K U
    have hle : (X ∩ (inside g K ∩ border g U)).card ≤ (inside g K ∩ border g U).card :=
      card_le_card inter_subset_right
    omega
  obtain ⟨hY, hEY, hCY⟩ := lifted_walk K hcov he hc
  have heq : (inside h K)ᶜ ∪ (inside h K ∩ Y) = Y := hY
  exact paired_extension K hne (inside h K ∩ Y) inter_subset_left hI hd hp
    (heq.symm ▸ (show EvenState h Y from hEY))
    (heq.symm ▸ (show Connected h Y from hCY))
    hf a ha (lifted_cuts K hcov ho 5 le_rfl a fun U hn hu hd' => (hcut U hn hu hd').2)

/-- If `Xᶜ` connects the core, there are no cuts to test. -/
theorem feedback_cycle [Nontrivial V] (r : V)
    (hc : Connected g X) (he : EvenState g X) (ho : EvenState g Xᶜ)
    (K : Finset V)
    (hforest : ∀ e ∈ inside g Kᶜ, ∃ U : Finset V, inside g Kᶜ ∩ border g U = {e})
    (h4 : ∀ v ∉ K, (border g {v}).card = 4 ∧ border g {v} ⊆ X) (hne : K.Nonempty)
    (hjoin : Joins g Xᶜ K) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  refine omit_cut_walk r hc he ho K hforest h4 hne (fun _ => 0) (by simp) ?_
  intro U hn hu hd
  exact (joins_iff_cut.mp hjoin U hn hu (hd.mono_right inter_subset_right)).elim

#print axioms feedback_cycle
#print axioms omit_cut_walk

end
end RailBridge.Uniform
