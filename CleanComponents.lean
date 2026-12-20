import EqualFlow

/-!
# Clean components after `reroute`

Each clean component for `tie x a b` stays clean after `reroute g v a b`.
The `off` value stays equal after `reroute g v a b`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

private lemma tip_not_mem {e : E} (he : e ∈ border g {v}) (hv : v ∉ U)
    (heX : e ∈ X) (hdisj : Disjoint X (across g univ U)) : tip g v e ∉ U := by
  intro ht
  refine disjoint_left.mp hdisj heX (mem_across.mpr ⟨mem_univ _, mem_univ _, ?_⟩)
  rcases (tip_edge he).2 with h | h <;> rw [h] <;> simp [hv, ht]

private lemma clean_reroute (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b)
    (hd : Disjoint D (border g {v})) (x : E → ZMod 2)
    (hU : clean g v D (selected (tie x a b)) U) :
    clean (reroute g v a b) v (insert a D) (selected x) U := by
  rcases hU with ⟨hpart, hv, hD⟩
  obtain ⟨hne, _, hjoins, hdisj⟩ := mem_clusters.mp hpart
  have htips : x a ≠ 0 → tip g v a ∉ U ∧ tip g v b ∉ U := by
    intro hxa
    have haX : a ∈ selected (tie x a b) := by
      simp [selected, tie, Function.update_of_ne hab, hxa]
    have hbX : b ∈ selected (tie x a b) := by
      simp [selected, tie, hxa]
    exact ⟨tip_not_mem ha hv haX hdisj, tip_not_mem hb hv hbX hdisj⟩
  have hnot_border : ∀ {e : E}, e ∈ inside g U → e ∉ border g {v} := by
    intro e he hb'
    obtain ⟨h1, h2⟩ := mem_inside.mp he
    have h1' : (g e).1 ≠ v := fun h => hv (h ▸ h1)
    have h2' : (g e).2 ≠ v := fun h => hv (h ▸ h2)
    exact (mem_border.mp hb') (by simp [h1', h2'])
  refine ⟨mem_clusters.mpr ⟨hne, subset_univ U, ?_, ?_⟩, hv, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ f hf
    refine hjoins u₁ hu₁ u₂ hu₂ f fun e he => ?_
    obtain ⟨heX, heU⟩ := mem_inter.mp he
    have hea : e ≠ a := fun h => hnot_border heU (h ▸ ha)
    have heb : e ≠ b := fun h => hnot_border heU (h ▸ hb)
    have heX' : e ∈ selected x := by
      simpa [selected, tie, Function.update_of_ne heb] using heX
    have hge : reroute g v a b e = g e := by simp [reroute, hea, heb]
    have heU' : e ∈ inside (reroute g v a b) U := by
      simpa [mem_inside, hge] using heU
    simpa [hge] using hf e (mem_inter.mpr ⟨heX', heU'⟩)
  · rw [disjoint_left]
    intro e heX heA
    obtain ⟨_, _, hneU⟩ := mem_across.mp heA
    rcases eq_or_ne e a with rfl | hea
    · have hxa : x e ≠ 0 := (mem_filter.mp heX).2
      obtain ⟨hta, htb⟩ := htips hxa
      exact hneU (by simp [reroute, hta, htb])
    · rcases eq_or_ne e b with rfl | heb
      · exact hneU (by simp [reroute, hab.symm])
      · have heX' : e ∈ selected (tie x a b) := by
          simpa [selected, tie, Function.update_of_ne heb] using heX
        have hge : reroute g v a b e = g e := by simp [reroute, hea, heb]
        exact disjoint_left.mp hdisj heX'
          (mem_across.mpr ⟨mem_univ _, mem_univ _, by simpa [hge] using hneU⟩)
  · intro e he
    obtain ⟨heD, heX⟩ := mem_inter.mp he
    rcases mem_insert.mp heD with rfl | heD
    · have hxa : x e ≠ 0 := (mem_filter.mp heX).2
      simpa [reroute] using (htips hxa).1
    · have hea : e ≠ a := fun h => disjoint_left.mp hd (h ▸ heD) ha
      have heb : e ≠ b := fun h => disjoint_left.mp hd (h ▸ heD) hb
      have heX' : e ∈ selected (tie x a b) := by
        simpa [selected, tie, Function.update_of_ne heb] using heX
      simpa [reroute, hea, heb] using hD e (mem_inter.mpr ⟨heD, heX'⟩)

theorem score_reroute (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b)
    (hd : Disjoint D (border g {v})) (x : E → ZMod 2) :
    score g v D (selected (tie x a b)) ≤
      score (reroute g v a b) v (insert a D) (selected x) := by
  classical
  unfold score
  exact_mod_cast card_le_card fun U hU =>
    mem_filter.mpr ⟨mem_univ U, clean_reroute ha hb hab hd x (mem_filter.mp hU).2⟩

omit [Fintype V] in
theorem off_reroute (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b)
    (hd : Disjoint D (border g {v})) (x : E → ZMod 2) :
    off (reroute g v a b) v (insert a D) (selected x) =
      off g v D (selected (tie x a b)) := by
  unfold off
  refine if_congr ?_ rfl rfl
  simp only [disjoint_left, mem_union, mem_insert]
  constructor
  · intro h e heX heS
    rcases eq_or_ne e a with rfl | hea
    · have hxa : x e ≠ 0 := by simpa [selected, tie, Function.update_of_ne hab] using heX
      exact h (mem_filter.mpr ⟨mem_univ e, hxa⟩) (Or.inl (Or.inl rfl))
    · rcases eq_or_ne e b with rfl | heb
      · have hxa : x a ≠ 0 := by simpa [selected, tie] using heX
        exact h (mem_filter.mpr ⟨mem_univ a, hxa⟩) (Or.inl (Or.inl rfl))
      · have heX' : e ∈ selected x := by
          simpa [selected, tie, Function.update_of_ne heb] using heX
        refine h heX' ?_
        rcases heS with heD | heB
        · exact Or.inl (Or.inr heD)
        · exact Or.inr (by simpa [mem_border, reroute, hea, heb] using heB)
  · intro h e heX heS
    rcases eq_or_ne e a with rfl | hea
    · have hxa : x e ≠ 0 := (mem_filter.mp heX).2
      have haX : e ∈ selected (tie x e b) := by
        simp [selected, tie, Function.update_of_ne hab, hxa]
      exact h haX (Or.inr ha)
    · rcases eq_or_ne e b with rfl | heb
      · rcases heS with (rfl | hbD) | hbB
        · exact hab rfl
        · exact disjoint_left.mp hd hbD hb
        · exact (mem_border.mp hbB) (by simp [reroute, hab.symm])
      · have heX' : e ∈ selected (tie x a b) := by
          simpa [selected, tie, Function.update_of_ne heb] using heX
        refine h heX' ?_
        rcases heS with (rfl | heD) | heB
        · exact (hea rfl).elim
        · exact Or.inl heD
        · exact Or.inr (by simpa [mem_border, reroute, hea, heb] using heB)

end
end RailBridge.Uniform

/-!
# Averages after `reroute`

The average `score` does not decrease after `reroute g v a b`.
The average `off` value is not more than 2 times its initial value.
This value is equal to its initial value if `border g {v}` has 2 edges.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

omit [Fintype V] in
private lemma average_off_reroute (ha : a ∈ border g {v}) (hb : b ∈ border g {v})
    (hab : a ≠ b) (hd : Disjoint D (border g {v})) :
    average (reroute g v a b) (off (reroute g v a b) v (insert a D)) =
      (∑ z ∈ aligned g a b, off g v D (selected z)) / ((aligned g a b).card : ℝ) := by
  unfold average
  rw [sum_congr rfl fun x _ => off_reroute ha hb hab hd x,
    tied_average hab (reroute_flow ha hb hab)]

theorem score_gain (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b)
    (hd : Disjoint D (border g {v})) :
    average g (score g v D) ≤
      average (reroute g v a b) (score (reroute g v a b) v (insert a D)) := by
  classical
  calc
    average g (score g v D)
        = ∑ U : Finset V,
            (((allCycles g).filter fun x => clean g v D (selected x) U).card : ℝ) /
              (allCycles g).card :=
          score_sum g v D (allCycles g)
    _ ≤ ∑ U : Finset V,
            (((aligned g a b).filter fun x => clean g v D (selected x) U).card : ℝ) /
              (aligned g a b).card :=
          sum_le_sum fun U _ =>
            aligned_gain fun x hx hne hc => clean_translate ha hb hx hne hc
    _ = (∑ z ∈ aligned g a b, score g v D (selected z)) / ((aligned g a b).card : ℝ) :=
          (score_sum g v D (aligned g a b)).symm
    _ = (∑ x ∈ allCycles (reroute g v a b), score g v D (selected (tie x a b))) /
          ((allCycles (reroute g v a b)).card : ℝ) :=
          (tied_average hab (reroute_flow ha hb hab) (score g v D)).symm
    _ ≤ average (reroute g v a b) (score (reroute g v a b) v (insert a D)) :=
          div_le_div_of_nonneg_right
            (sum_le_sum fun x _ => score_reroute ha hb hab hd x)
            (Nat.cast_nonneg _)

omit [Fintype V] in
theorem off_gain (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b)
    (hd : Disjoint D (border g {v})) :
    average (reroute g v a b) (off (reroute g v a b) v (insert a D)) ≤
      2 * average g (off g v D) := by
  rw [average_off_reroute ha hb hab hd]
  unfold average
  have hoff : ∀ X : Finset E, 0 ≤ off g v D X := fun X => by
    unfold off
    split <;> norm_num
  have hsum :
      ∑ z ∈ aligned g a b, off g v D (selected z) ≤
        ∑ x ∈ allCycles g, off g v D (selected x) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hoff _
  rcases aligned_cases g a b with hEq | hHalf
  · rw [hEq]
    have hnonneg :
        0 ≤ (∑ x ∈ allCycles g, off g v D (selected x)) / ((allCycles g).card : ℝ) :=
      div_nonneg (sum_nonneg fun _ _ => hoff _) (Nat.cast_nonneg _)
    linarith
  · have hcard : ((allCycles g).card : ℝ) = 2 * ((aligned g a b).card : ℝ) := by
      exact_mod_cast hHalf
    rw [hcard, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

omit [Fintype V] in
theorem off_two (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b)
    (hd : Disjoint D (border g {v})) (hs : (border g {v}).card = 2) :
    average (reroute g v a b) (off (reroute g v a b) v (insert a D)) =
      average g (off g v D) := by
  rw [average_off_reroute ha hb hab hd]
  unfold average
  have hstar : border g {v} = {a, b} := by
    have hsub : {a, b} ⊆ border g {v} := by
      simp [insert_subset_iff, ha, hb]
    exact (eq_of_subset_of_card_le hsub (by rw [hs, card_pair hab])).symm
  have haligned : aligned g a b = allCycles g :=
    filter_eq_self.mpr fun x hx => two_equal hstar hab (mem_cycle.mp hx)
  rw [haligned]

end
end RailBridge.Uniform

/-!
# Start and end values of `score`

When `D` is empty, `score` is one less than the number of parts.
When `border g {v}` is empty and no edge in `D` starts at `v`, an edge in `D ∩ X` removes a second part.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

private lemma singleton_mem_clusters (hv : border g {v} = ∅) :
    ({v} : Finset V) ∈ (clusters g X univ).parts := by
  refine mem_clusters.mpr ⟨singleton_nonempty v, subset_univ _, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ f _
    rw [mem_singleton.mp hw₁, mem_singleton.mp hw₂]
  · simp [across, hv]

theorem score_start (g : E → V × V) (v : V) (X : Finset E) :
    score g v ∅ X = ((clusters g X univ).parts.card : ℝ) - 1 := by
  classical
  set P := clusters g X univ
  have hv_mem : P.part v ∈ P.parts := P.part_mem.mpr (mem_univ v)
  have hfilter : univ.filter (clean g v ∅ X) = P.parts.erase (P.part v) := by
    ext U
    simp only [mem_filter, mem_univ, true_and, clean, empty_inter, not_mem_empty, IsEmpty.forall_iff,
      implies_true, and_true, mem_erase]
    constructor
    · rintro ⟨hU, hvU⟩
      exact ⟨fun h => hvU (h ▸ P.mem_part_self.mpr (mem_univ v)), hU⟩
    · rintro ⟨hne, hU⟩
      exact ⟨hU, fun hvU => hne (P.part_eq_of_mem hU hvU).symm⟩
  have hpos : 1 ≤ P.parts.card := card_pos.mpr ⟨P.part v, hv_mem⟩
  unfold score
  rw [hfilter, card_erase_of_mem hv_mem, Nat.cast_sub hpos, Nat.cast_one]

theorem score_end (hv : border g {v} = ∅) (hd : ∀ e ∈ D, (g e).1 ≠ v) (X : Finset E) :
    score g v D X ≤ ((clusters g X univ).parts.card : ℝ) - 2 + off g v D X := by
  classical
  set P := clusters g X univ
  by_cases hdisj : Disjoint X (D ∪ border g {v})
  · have hle : score g v D X ≤ score g v ∅ X := by
      unfold score
      exact Nat.cast_le.mpr (card_le_card fun U hU => by
        obtain ⟨hUp, hvU, _⟩ := (mem_filter.mp hU).2
        exact mem_filter.mpr ⟨mem_univ U, hUp, hvU, by simp⟩)
    rw [score_start] at hle
    simp only [off, if_pos hdisj]
    linarith
  · have hdisjD : ¬ Disjoint X D := by simpa [hv] using hdisj
    obtain ⟨e, heX, heD⟩ := not_disjoint_iff.mp hdisjD
    have hv_mem : ({v} : Finset V) ∈ P.parts := singleton_mem_clusters hv
    have he_mem : P.part (g e).1 ∈ P.parts := P.part_mem.mpr (mem_univ _)
    have hne : P.part (g e).1 ≠ {v} := by
      intro heq
      have h1 : (g e).1 ∈ ({v} : Finset V) := heq ▸ P.mem_part_self.mpr (mem_univ _)
      exact hd e heD (mem_singleton.mp h1)
    have he_erase : P.part (g e).1 ∈ P.parts.erase {v} := mem_erase.mpr ⟨hne, he_mem⟩
    have hsub : univ.filter (clean g v D X) ⊆ (P.parts.erase {v}).erase (P.part (g e).1) := by
      intro U hU
      obtain ⟨hUp, hvU, hDU⟩ := (mem_filter.mp hU).2
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hUp⟩⟩
      · intro heq
        exact hDU e (mem_inter.mpr ⟨heD, heX⟩) (heq ▸ P.mem_part_self.mpr (mem_univ _))
      · intro heq
        exact hvU (heq ▸ mem_singleton_self v)
    have hcard1 : (P.parts.erase {v}).card = P.parts.card - 1 := card_erase_of_mem hv_mem
    have hcard2 : ((P.parts.erase {v}).erase (P.part (g e).1)).card = (P.parts.erase {v}).card - 1 :=
      card_erase_of_mem he_erase
    have hpos : 0 < (P.parts.erase {v}).card := card_pos.mpr ⟨_, he_erase⟩
    have hleN : (univ.filter (clean g v D X)).card ≤ P.parts.card - 2 := by
      have := card_le_card hsub
      omega
    have hleR : ((univ.filter (clean g v D X)).card : ℝ) ≤ ((P.parts.card - 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hleN
    rw [Nat.cast_sub (by omega : 2 ≤ P.parts.card), Nat.cast_ofNat] at hleR
    simpa [score, off, hdisj] using hleR

end
end RailBridge.Uniform

/-!
# Average part totals

The initial score excludes the component of the selected vertex.
An active mark removes a second component from the count at the end.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

omit [Fintype V] [DecidableEq V] in
private theorem average_add (F H : Finset E → ℝ) :
    average g (fun X => F X + H X) = average g F + average g H := by
  simp only [average, sum_add_distrib, add_div]

omit [Fintype V] [DecidableEq V] in
private theorem average_sub (F H : Finset E → ℝ) :
    average g (fun X => F X - H X) = average g F - average g H := by
  simp only [average, sum_sub_distrib, sub_div]

theorem score_cost {h : E → V × V} (hv : border h {v} = ∅)
    (hd : ∀ e ∈ D, (h e).1 ≠ v)
    (hs : average g (score g v ∅) ≤ average h (score h v D)) :
    average g (fun X => ((clusters g X univ).parts.card : ℝ) - 1) + 1 ≤
      average h (fun X => ((clusters h X univ).parts.card : ℝ) - 1) +
      average h (off h v D) := by
  have hstart : score g v ∅ = fun X => ((clusters g X univ).parts.card : ℝ) - 1 :=
    funext (score_start g v)
  rw [hstart] at hs
  have hend : average h (score h v D) ≤
      average h (fun X => (((clusters h X univ).parts.card : ℝ) - 1) - 1 + off h v D X) :=
    average_mono fun X => by
      have := score_end hv hd X
      linarith
  rw [average_add, average_sub, average_one] at hend
  linarith

end
end RailBridge.Uniform
