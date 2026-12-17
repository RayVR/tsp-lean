import QuartetRobust
import QuartetDistance

/-!
Each clean quartet table extends across one new twin city.
-/

namespace TourDecomposition.Quartet

open Finset TreeBalance

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- A strict bound for all table entries. -/
def costBound (q : V → V → ℚ) : ℚ :=
  1 + ∑ i : V, ∑ j : V, |q i j|

omit [LinearOrder V] in
theorem costBound_pos (q : V → V → ℚ) : 0 < costBound q := by
  unfold costBound
  have hsum : 0 ≤ ∑ i : V, ∑ j : V, |q i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  linarith

omit [LinearOrder V] in
theorem abs_le_costBound (q : V → V → ℚ) (u v : V) : |q u v| ≤ costBound q := by
  have hterm : |q u v| ≤ ∑ j : V, |q u j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (q u j)) (Finset.mem_univ v)
  have hrow : ∑ j : V, |q u j| ≤ ∑ i : V, ∑ j : V, |q i j| :=
    Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (q i j)) (Finset.mem_univ u)
  unfold costBound
  linarith

/-- Add a twin with a pair cost below the fixed perturbation bound. -/
def uniformTwinCost (q : V → V → ℚ) (ε : ℚ) (a x : V) (u v : V) : ℚ :=
  if (u = a ∧ v = x) ∨ (u = x ∧ v = a) then
    -4 * (costBound q + ε + 1) - 1
  else if u = x then q a v
  else if v = x then q u a
  else q u v

theorem uniformTwinCost_symm {q : V → V → ℚ} (hs : ∀ u v, q u v = q v u)
    (ε : ℚ) (a x : V) :
    ∀ u v, uniformTwinCost q ε a x u v = uniformTwinCost q ε a x v u := by
  intro u v
  unfold uniformTwinCost
  by_cases hax : (u = a ∧ v = x) ∨ (u = x ∧ v = a)
  · have hax' : (v = a ∧ u = x) ∨ (v = x ∧ u = a) := by tauto
    simp [hax,hax']
  · have hax' : ¬ ((v = a ∧ u = x) ∨ (v = x ∧ u = a)) := by tauto
    by_cases hu : u = x <;> by_cases hv : v = x <;> simp [hax,hax',hu,hv,hs]

theorem uniformTwinCost_old {q : V → V → ℚ} {S : Finset V} {ε : ℚ} {a x u v : V}
    (hx : x ∉ S) (hu : u ∈ S) (hv : v ∈ S) : uniformTwinCost q ε a x u v = q u v := by
  have hux : u ≠ x := fun h => hx (h ▸ hu)
  have hvx : v ≠ x := fun h => hx (h ▸ hv)
  simp [uniformTwinCost,hux,hvx]

omit [LinearOrder V] in
private theorem uniform_extreme_lt (q : V → V → ℚ) (ε : ℚ) (u v w : V) :
    (-4 * (costBound q + ε + 1) - 1) + q u v + 4 * ε < q u w + q v w := by
  have hp := costBound_pos q
  have h₁ := (abs_le.mp (abs_le_costBound q u v)).2
  have h₂ := (abs_le.mp (abs_le_costBound q u w)).1
  have h₃ := (abs_le.mp (abs_le_costBound q v w)).1
  linarith

private theorem margin_cherry {q : V → V → ℚ} {S : Finset V} {ε : ℚ} {a x : V}
    (ha : a ∈ S) (hx : x ∉ S) :
    MarginOn (uniformTwinCost q ε a x) (insert x S) {a,x} ε := by
  intro u v z y hu hv hz hy huA hzA hvA hyA huz hvy
  have hv_cases : v = a ∨ v = x := by simpa using hvA
  have hy_cases : y = a ∨ y = x := by simpa using hyA
  have hvy_pair : (v = a ∧ y = x) ∨ (v = x ∧ y = a) := by
    rcases hv_cases with rfl|rfl <;> rcases hy_cases with rfl|rfl <;> simp_all
  have huS : u ∈ S := (Finset.mem_insert.mp hu).resolve_left fun h => huA (by simp [h])
  have hzS : z ∈ S := (Finset.mem_insert.mp hz).resolve_left fun h => hzA (by simp [h])
  have hua : u ≠ a := fun h => huA (by simp [h])
  have hza : z ≠ a := fun h => hzA (by simp [h])
  have hux : u ≠ x := fun h => hx (h ▸ huS)
  have hzx : z ≠ x := fun h => hx (h ▸ hzS)
  rcases hvy_pair with hvy_pair|hvy_pair
  · rcases hvy_pair with ⟨hv_eq,hy_eq⟩
    subst v
    subst y
    simp [uniformTwinCost,hua,hza,hux,hzx]
    linarith [uniform_extreme_lt q ε u z a]
  · rcases hvy_pair with ⟨hv_eq,hy_eq⟩
    subst v
    subst y
    simp [uniformTwinCost,hua,hza,hux,hzx]
    linarith [uniform_extreme_lt q ε u z a]

private theorem margin_old_subtree {q : V → V → ℚ} {S A : Finset V} {ε : ℚ}
    {a x : V} (hs : ∀ u v, q u v = q v u) (ha : a ∈ S) (hx : x ∉ S)
    (hsub : A ⊆ S.erase a) (h : MarginOn q S A ε) :
    MarginOn (uniformTwinCost q ε a x) (insert x S) A ε := by
  intro u v z y hu hv hz hy huA hzA hvA hyA huz hvy
  have hvS : v ∈ S := mem_of_mem_erase (hsub hvA)
  have hyS : y ∈ S := mem_of_mem_erase (hsub hyA)
  have hva : v ≠ a := (mem_erase.mp (hsub hvA)).1
  have hya : y ≠ a := (mem_erase.mp (hsub hyA)).1
  have hvx : v ≠ x := fun he => hx (he ▸ hvS)
  have hyx : y ≠ x := fun he => hx (he ▸ hyS)
  rcases Finset.mem_insert.mp hu with hu_eq|huS
  · subst u
    have hxa : x ≠ a := fun he => hx (he ▸ ha)
    by_cases hza : z = a
    · subst z
      simp [uniformTwinCost,hxa,hva,hya,hvx,hyx]
      linarith [uniform_extreme_lt q ε v y a,hs v a,hs y a]
    · have hzS : z ∈ S := (Finset.mem_insert.mp hz).resolve_left huz.symm
      have hzx : z ≠ x := fun he => hx (he ▸ hzS)
      have haz : a ≠ z := Ne.symm hza
      have hmain := h a v z y ha hvS hzS hyS
        (fun hA => (mem_erase.mp (hsub hA)).1 rfl) hzA hvA hyA haz hvy
      simpa [uniformTwinCost,hxa,hza,hva,hya,hvx,hyx,hzx] using hmain
  · rcases Finset.mem_insert.mp hz with hz_eq|hzS
    · subst z
      have hxa : x ≠ a := fun he => hx (he ▸ ha)
      by_cases hua : u = a
      · subst u
        simp [uniformTwinCost,hxa,hva,hya,hvx,hyx]
        linarith [uniform_extreme_lt q ε v y a,hs v a,hs y a]
      · have hux : u ≠ x := fun he => hx (he ▸ huS)
        have hmain := h u v a y huS hvS ha hyS huA
          (fun hA => (mem_erase.mp (hsub hA)).1 rfl) hvA hyA hua hvy
        simpa [uniformTwinCost,hxa,hua,hva,hya,hvx,hyx,hux] using hmain
    · have hux : u ≠ x := fun he => hx (he ▸ huS)
      have hzx : z ≠ x := fun he => hx (he ▸ hzS)
      have hmain := h u v z y huS hvS hzS hyS huA hzA hvA hyA huz hvy
      simpa [uniformTwinCost,hux,hzx,hvx,hyx] using hmain

omit [Fintype V] [LinearOrder V] in
private theorem margin_singleton (q : V → V → ℚ) (S : Finset V) (a : V) (ε : ℚ) :
    MarginOn q S {a} ε := by
  intro u v z y hu hv hz hy huA hzA hvA hyA huz hvy
  exact False.elim (hvy ((Finset.mem_singleton.mp hvA).trans
    (Finset.mem_singleton.mp hyA).symm))

omit [Fintype V] [LinearOrder V] in
private theorem margin_of_subset {q : V → V → ℚ} {S A : Finset V} {ε : ℚ}
    (hSA : S ⊆ A) : MarginOn q S A ε := by
  intro u v z y hu hv hz hy huA hzA hvA hyA huz hvy
  exact False.elim (huA (hSA hu))

/-- One twin preserves the quartet margin at the same radius. -/
theorem uniform_good_insert_twin {q : V → V → ℚ} {S : Finset V} {a x : V} {ε : ℚ}
    (hs : ∀ u v, q u v = q v u) (hg : Good q S) (hm : QuartetMargin q S ε)
    (hε : 0 ≤ ε) (ha : a ∈ S) (hx : x ∉ S) :
    Good (uniformTwinCost q ε a x) (insert x S) ∧
      QuartetMargin (uniformTwinCost q ε a x) (insert x S) ε := by
  let q' := uniformTwinCost q ε a x
  have hs' : ∀ u v, q' u v = q' v u := uniformTwinCost_symm hs ε a x
  let cherry : BinTree V := .node (.leaf a) (.leaf x)
  by_cases hn : 1 < S.card
  · obtain ⟨w,hwbuild,ht,hleaves,hstrict⟩ := hg.build hs ha hn
    let old : BinTree V := .node (.leaf a) w
    let t : BinTree V := .node cherry w
    have hwleaves : w.leaves = S.erase a := by
      have hleaves' : ({a} : Finset V) ∪ w.leaves = S := by
        simpa only [BinTree.leaves] using hleaves
      have ha_not : a ∉ w.leaves := by
        have hd := ht.1
        simpa [BinTree.leaves,Finset.disjoint_singleton_left] using hd
      ext v
      simp only [Finset.mem_erase]
      constructor
      · intro hv
        exact ⟨fun h => ha_not (h ▸ hv),by
          have : v ∈ ({a} ∪ w.leaves : Finset V) := Finset.mem_union_right _ hv
          rwa [hleaves'] at this⟩
      · rintro ⟨hva,hvS⟩
        have : v ∈ ({a} ∪ w.leaves : Finset V) := by rwa [hleaves']
        exact (Finset.mem_union.mp this).resolve_left fun h => hva (Finset.mem_singleton.mp h)
    have ht_disjoint : t.DisjointSubtrees := by
      have hwdisj : w.DisjointSubtrees := ht.2.2
      have hxa : x ≠ a := fun h => hx (h ▸ ha)
      have hleft : cherry.DisjointSubtrees := by
        simp [cherry,BinTree.DisjointSubtrees,BinTree.leaves,hxa]
      have hroot : Disjoint cherry.leaves w.leaves := by
        rw [Finset.disjoint_left]
        intro v hvC hvW
        have hvE := mem_erase.mp (hwleaves ▸ hvW)
        simp only [cherry,BinTree.leaves,Finset.mem_union,Finset.mem_singleton] at hvC
        rcases hvC with rfl|rfl
        · exact hvE.1 rfl
        · exact hx hvE.2
      exact ⟨hroot,hleft,hwdisj⟩
    have ht_leaves : t.leaves = insert x S := by
      simp only [t,cherry,BinTree.leaves]
      rw [hwleaves]
      ext v
      simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_erase,
        Finset.mem_insert]
      constructor
      · rintro ((rfl | rfl) | ⟨-,hv⟩)
        · exact Or.inr ha
        · exact Or.inl rfl
        · exact Or.inr hv
      · rintro (rfl | hv)
        · exact Or.inl (Or.inr rfl)
        · by_cases hva : v = a
          · exact Or.inl (Or.inl hva)
          · exact Or.inr ⟨hva,hv⟩
    have hold_strict : ∀ A ∈ old.sides, StrictOn q S A := by
      intro A hA
      rcases Finset.mem_union.mp hA with hA|hA
      · exact hstrict A hA
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
        exact strictOn_compl hs (hstrict B hB)
    have hold_margin := margins_of_quartetMargin hs hold_strict hm
    have ht_margin : ∀ A ∈ t.subtrees, MarginOn q' (insert x S) A ε := by
      intro A hA
      simp only [t,cherry,BinTree.subtrees,BinTree.leaves,Finset.mem_insert,
        Finset.mem_union,Finset.mem_singleton] at hA
      rcases hA with hroot|hrest
      · rw [hroot]
        apply margin_of_subset
        intro v hv
        simp only [Finset.mem_insert] at hv
        simp only [Finset.mem_union,Finset.mem_singleton]
        rw [hwleaves]
        simp only [Finset.mem_erase]
        rcases hv with rfl | hv
        · exact Or.inl (Or.inr rfl)
        · by_cases hva : v = a
          · exact Or.inl (Or.inl hva)
          · exact Or.inr ⟨hva,hv⟩
      · rcases hrest with hcherry|hAw
        rcases hcherry with hcherry|hleaf
        · rw [hcherry]
          exact margin_cherry ha hx
        · rcases hleaf with haLeaf|hxLeaf
          · rw [haLeaf]
            exact margin_singleton q' (insert x S) a ε
          · rw [hxLeaf]
            exact margin_singleton q' (insert x S) x ε
        · have hAold : A ∈ old.subtrees := by simp [old,BinTree.subtrees,hAw]
          apply margin_old_subtree hs ha hx
          · rw [← hwleaves]
            exact BinTree.subset_leaves_of_mem_subtrees hAw
          · apply hold_margin A
            exact Finset.mem_union_left _ hAold
    apply (uniform_tree_iff_good_quartetMargin q' hs' (insert x S) ε hε a).mp
    refine ⟨attachExceptions t,attachExceptions_disjoint t ht_disjoint,
      attachExceptions_leaves t,?_⟩
    intro c hc hwithin
    apply attachExceptions_strict_sides ht_leaves hc
    intro A hA
    exact robustOn_of_margin (ht_margin A hA) c hc hwithin
  · have hS : S = {a} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨ha,?_⟩
      intro y hy
      exact Finset.card_le_one.mp (le_of_not_gt hn) y hy a ha
    let t : BinTree V := cherry
    have hxa : x ≠ a := fun h => hx (h ▸ ha)
    have ht : t.DisjointSubtrees := by
      simp [t,cherry,BinTree.DisjointSubtrees,BinTree.leaves,hxa]
    have hl : t.leaves = insert x S := by
      ext v
      simp only [t,cherry,BinTree.leaves,hS,Finset.mem_union,Finset.mem_singleton,
        Finset.mem_insert]
      tauto
    have ht_margin : ∀ A ∈ t.subtrees, MarginOn q' (insert x S) A ε := by
      intro A hA
      simp only [t,cherry,BinTree.subtrees,BinTree.leaves,Finset.mem_insert,
        Finset.mem_union,Finset.mem_singleton] at hA
      rcases hA with hA|hA|hA
      · rw [hA]
        apply margin_of_subset
        intro v hv
        simp only [Finset.mem_insert] at hv
        simp only [Finset.mem_union,Finset.mem_singleton]
        rcases hv with rfl | hv
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_singleton.mp (hS ▸ hv))
      · rw [hA]
        exact margin_singleton q' (insert x S) a ε
      · rw [hA]
        exact margin_singleton q' (insert x S) x ε
    apply (uniform_tree_iff_good_quartetMargin q' hs' (insert x S) ε hε a).mp
    refine ⟨attachExceptions t,attachExceptions_disjoint t ht,attachExceptions_leaves t,?_⟩
    intro c hc hwithin
    apply attachExceptions_strict_sides hl hc
    intro A hA
    exact robustOn_of_margin (ht_margin A hA) c hc hwithin

omit [Fintype V] in
private theorem good_singleton (q : V → V → ℚ) (r : V) : Good q {r} := by
  intro z hz a ha
  have hzr : z = r := Finset.mem_singleton.mp hz
  have har : a = r := Finset.mem_singleton.mp (Finset.mem_of_mem_erase ha)
  exact False.elim ((Finset.mem_erase.mp ha).1 (har.trans hzr.symm))

omit [Fintype V] [LinearOrder V] in
private theorem quartetMargin_singleton (q : V → V → ℚ) (r : V) (ε : ℚ) :
    QuartetMargin q {r} ε := by
  intro a ha b hb c hc d hd hab
  exact False.elim (hab ((Finset.mem_singleton.mp ha).trans
    (Finset.mem_singleton.mp hb).symm))

omit [Fintype V] [LinearOrder V] in
theorem quartetMargin_zero (q : V → V → ℚ) (S : Finset V) : QuartetMargin q S 0 := by
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd hw
  simpa [WinsMargin] using hw

private theorem exists_uniform_union {q : V → V → ℚ} {S : Finset V} {a : V} {ε : ℚ}
    (hs : ∀ u v, q u v = q v u) (hc : Good q S ∧ QuartetMargin q S ε) (hε : 0 ≤ ε)
    (ha : a ∈ S) (D : Finset V) (hSD : Disjoint S D) :
    ∃ q' : V → V → ℚ, (∀ u v, q' u v = q' v u) ∧
      (Good q' (S ∪ D) ∧ QuartetMargin q' (S ∪ D) ε) ∧
      ∀ u ∈ S, ∀ v ∈ S, q' u v = q u v := by
  induction D using Finset.induction_on generalizing q S with
  | empty =>
      exact ⟨q,hs,by simpa using hc,fun _ _ _ _ => rfl⟩
  | @insert x D hxD ih =>
      have hxS : x ∉ S := (Finset.disjoint_insert_right.mp hSD).1
      have hSD' : Disjoint S D := (Finset.disjoint_insert_right.mp hSD).2
      obtain ⟨p,hps,hpc,hpq⟩ := ih hs hc ha hSD'
      have hxU : x ∉ S ∪ D := by simp [hxS,hxD]
      let p' := uniformTwinCost p ε a x
      refine ⟨p',uniformTwinCost_symm hps ε a x,?_,?_⟩
      · have hnew := uniform_good_insert_twin hps hpc.1 hpc.2 hε
          (Finset.mem_union_left D ha) hxU
        simpa only [p',Finset.union_insert] using hnew
      · intro u hu v hv
        calc
          p' u v = p u v := uniformTwinCost_old hxU
            (Finset.mem_union_left D hu) (Finset.mem_union_left D hv)
          _ = q u v := hpq u hu v hv

/-- A clean nonempty table has a global extension with the same fixed margin. -/
theorem exists_uniform_extension_of_nonempty {q : V → V → ℚ} {S : Finset V} {ε : ℚ}
    (hs : ∀ u v, q u v = q v u) (hc : Good q S ∧ QuartetMargin q S ε) (hε : 0 ≤ ε)
    (hne : S.Nonempty) :
    ∃ q' : V → V → ℚ, (∀ u v, q' u v = q' v u) ∧
      (Good q' univ ∧ QuartetMargin q' univ ε) ∧
      ∀ u ∈ S, ∀ v ∈ S, q' u v = q u v := by
  let a := S.min' hne
  have ha : a ∈ S := S.min'_mem hne
  have hdisj : Disjoint S Sᶜ := by
    rw [Finset.disjoint_left]
    exact fun v hv hv' => (Finset.mem_compl.mp hv') hv
  obtain ⟨q',hs',hc',heq⟩ := exists_uniform_union hs hc hε ha Sᶜ hdisj
  exact ⟨q',hs',by simpa only [Finset.union_compl] using hc',heq⟩

/-- A clean table has a global extension with the same fixed margin. -/
theorem exists_uniform_extension (q : V → V → ℚ) (hs : ∀ u v, q u v = q v u)
    (S : Finset V) {ε : ℚ} (hc : Good q S ∧ QuartetMargin q S ε) (hε : 0 ≤ ε) (r : V) :
    ∃ q' : V → V → ℚ, (∀ u v, q' u v = q' v u) ∧
      (Good q' univ ∧ QuartetMargin q' univ ε) ∧
      ∀ u ∈ S, ∀ v ∈ S, q' u v = q u v := by
  by_cases hne : S.Nonempty
  · exact exists_uniform_extension_of_nonempty hs hc hε hne
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hsingle : Good q {r} ∧ QuartetMargin q {r} ε :=
      ⟨good_singleton q r,quartetMargin_singleton q r ε⟩
    obtain ⟨q',hs',hc',heq⟩ :=
      exists_uniform_extension_of_nonempty hs hsingle hε (Finset.singleton_nonempty r)
    exact ⟨q',hs',hc',by simp [hS]⟩

omit [Fintype V] [LinearOrder V] in
theorem quartetMargin_congr {q q' : V → V → ℚ} {S : Finset V} {ε : ℚ}
    (heq : ∀ u ∈ S, ∀ v ∈ S, q u v = q' u v) :
    QuartetMargin q S ε ↔ QuartetMargin q' S ε := by
  constructor
  · intro hm a ha b hb c hc d hd hab hac had hbc hbd hcd hw
    have hw' : Wins q a b c d := by
      simpa only [Wins,heq a ha b hb,heq c hc d hd,heq a ha c hc,
        heq b hb d hd,heq a ha d hd,heq b hb c hc] using hw
    have hmargin := hm a ha b hb c hc d hd hab hac had hbc hbd hcd hw'
    simpa only [WinsMargin,heq a ha b hb,heq c hc d hd,heq a ha c hc,
      heq b hb d hd,heq a ha d hd,heq b hb c hc] using hmargin
  · intro hm a ha b hb c hc d hd hab hac had hbc hbd hcd hw
    have hw' : Wins q' a b c d := by
      simpa only [Wins,heq a ha b hb,heq c hc d hd,heq a ha c hc,
        heq b hb d hd,heq a ha d hd,heq b hb c hc] using hw
    have hmargin := hm a ha b hb c hc d hd hab hac had hbc hbd hcd hw'
    simpa only [WinsMargin,heq a ha b hb,heq c hc d hd,heq a ha c hc,
      heq b hb d hd,heq a ha d hd,heq b hb c hc] using hmargin

/-- The clean tests characterize a global repair that avoids the clean cities. -/
theorem uniformClean_iff_repair (q : V → V → ℚ) (hs : ∀ u v, q u v = q v u)
    (S : Finset V) (ε : ℚ) (hε : 0 ≤ ε) (r : V) :
    (Good q S ∧ QuartetMargin q S ε) ↔
      ∃ D : Finset V, ∃ q' : V → V → ℚ,
        Disjoint D S ∧ AgreesOff D q q' ∧ (∀ u v, q' u v = q' v u) ∧
          ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q' c univ ε →
            HasStrictTree c univ := by
  constructor
  · intro hc
    obtain ⟨q',hs',hc',heq⟩ := exists_uniform_extension q hs S hc hε r
    have hdisj : Disjoint Sᶜ S := by
      rw [Finset.disjoint_left]
      exact fun v hv hv' => (Finset.mem_compl.mp hv) hv'
    have hagree : AgreesOff Sᶜ q q' := by
      intro u hu v hv
      have huS : u ∈ S := by simpa using hu
      have hvS : v ∈ S := by simpa using hv
      exact (heq u huS v hvS).symm
    obtain ⟨t,ht,hleaves,hrobust⟩ :=
      (uniform_tree_iff_good_quartetMargin q' hs' univ ε hε r).mpr hc'
    refine ⟨Sᶜ,q',hdisj,hagree,hs',?_⟩
    intro c hcSymm hwithin
    exact ⟨t,ht,hleaves,hrobust c hcSymm hwithin⟩
  · rintro ⟨D,q',hDS,hagree,hs',htrees⟩
    have heq : ∀ u ∈ S, ∀ v ∈ S, q u v = q' u v := by
      intro u hu v hv
      apply hagree u
      · exact fun huD => Finset.disjoint_left.mp hDS huD hu
      · exact fun hvD => Finset.disjoint_left.mp hDS hvD hv
    have huniform := (perturbation_trees_iff_uniform hs' hε).mp htrees
    have hc' := (uniform_tree_iff_good_quartetMargin q' hs' univ ε hε r).mp huniform
    refine ⟨?_,?_⟩
    · exact (good_congr heq).mpr (hc'.1.subset (Finset.subset_univ S))
    · exact (quartetMargin_congr heq).mpr
        (fun a ha b hb c hc d hd => hc'.2 a (Finset.mem_univ a) b (Finset.mem_univ b)
          c (Finset.mem_univ c) d (Finset.mem_univ d))

/-- Clean tests on a complement characterize a repair on its selected cities. -/
theorem uniformClean_compl_iff_repair (q : V → V → ℚ) (hs : ∀ u v, q u v = q v u)
    (D : Finset V) (ε : ℚ) (hε : 0 ≤ ε) (r : V) :
    (Good q Dᶜ ∧ QuartetMargin q Dᶜ ε) ↔
      ∃ q' : V → V → ℚ, (∀ u v, q' u v = q' v u) ∧ AgreesOff D q q' ∧
        ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q' c univ ε →
          HasStrictTree c univ := by
  rw [uniformClean_iff_repair q hs Dᶜ ε hε r]
  constructor
  · rintro ⟨E,q',hED,hagree,hs',htrees⟩
    refine ⟨q',hs',?_,htrees⟩
    intro u huD v hvD
    apply hagree u
    · exact fun huE => Finset.disjoint_left.mp hED huE (Finset.mem_compl.mpr huD)
    · exact fun hvE => Finset.disjoint_left.mp hED hvE (Finset.mem_compl.mpr hvD)
  · rintro ⟨q',hs',hagree,htrees⟩
    refine ⟨D,q',?_,hagree,hs',htrees⟩
    rw [Finset.disjoint_left]
    exact fun v hv hv' => (Finset.mem_compl.mp hv') hv

/-- The robust exception count is the minimum touch budget for a fixed-radius repair. -/
theorem robust_repair_characterization (q : V → V → ℚ) (hs : ∀ u v, q u v = q v u)
    (ε : ℚ) (hε : 0 ≤ ε) (r : V) :
    let D := robustExceptions q ε
    (∃ q' : V → V → ℚ, (∀ u v, q' u v = q' v u) ∧ AgreesOff D q q' ∧
      ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q' c univ ε →
        HasStrictTree c univ) ∧
    ∀ E : Finset V,
      (∃ q' : V → V → ℚ, (∀ u v, q' u v = q' v u) ∧ AgreesOff E q q' ∧
        ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q' c univ ε →
          HasStrictTree c univ) → D.card ≤ E.card := by
  intro D
  have hiff (E : Finset V) := uniformClean_compl_iff_repair q hs E ε hε r
  obtain ⟨hclean,hmin⟩ := robust_spec q ε
  exact ⟨(hiff D).mp hclean,fun E hrepair => hmin E ((hiff E).mpr hrepair)⟩

/-- A repair changes only edges that touch the selected cities. -/
def TouchRepair (q : V → V → ℚ) (D : Finset V) : Prop :=
  ∃ q' : V → V → ℚ, (∀ u v, q' u v = q' v u) ∧ GloballyStrict q' ∧ AgreesOff D q q'

/-- The selected exceptions give a globally strict repair. -/
theorem exceptions_touchRepair (q : V → V → ℚ) (hs : ∀ u v, q u v = q v u) (r : V) :
    TouchRepair q (exceptions q) := by
  let D := exceptions q
  have hc : Good q Dᶜ ∧ QuartetMargin q Dᶜ 0 :=
    ⟨(exceptions_spec q).1,quartetMargin_zero q Dᶜ⟩
  obtain ⟨q',hs',hg',heq⟩ :=
    exists_uniform_extension q hs Dᶜ hc (by norm_num) r
  refine ⟨q',hs',?_,?_⟩
  · exact ⟨tree q' univ r,(hg'.1.tree_spec hs' r)⟩
  · intro u hu v hv
    exact (heq u (Finset.mem_compl.mpr hu) v (Finset.mem_compl.mpr hv)).symm

/-- The defect is the minimum number of touched cities in a strict repair. -/
theorem repair_characterization (q : V → V → ℚ) (hs : ∀ u v, q u v = q v u) (r : V) :
    TouchRepair q (exceptions q) ∧
      ∀ D : Finset V, TouchRepair q D → (exceptions q).card ≤ D.card := by
  refine ⟨exceptions_touchRepair q hs r,?_⟩
  rintro D ⟨q',hs',hg',ha⟩
  exact defect_le_touch_repair ha hs' hg'

/-- A strict repair fits the budget if and only if the quartet defect fits the budget. -/
theorem defect_le_iff_repair (q : V → V → ℚ) (hs : ∀ u v, q u v = q v u) (r : V)
    (k : ℕ) :
    (exceptions q).card ≤ k ↔ ∃ D : Finset V, D.card ≤ k ∧ TouchRepair q D := by
  constructor
  · intro hk
    exact ⟨exceptions q,hk,exceptions_touchRepair q hs r⟩
  · rintro ⟨D,hD,hrepair⟩
    exact ((repair_characterization q hs r).2 D hrepair).trans hD

#print axioms costBound_pos
#print axioms abs_le_costBound
#print axioms uniform_good_insert_twin
#print axioms exists_uniform_extension_of_nonempty
#print axioms exists_uniform_extension
#print axioms uniformClean_iff_repair
#print axioms uniformClean_compl_iff_repair
#print axioms robust_repair_characterization
#print axioms exceptions_touchRepair
#print axioms repair_characterization
#print axioms defect_le_iff_repair

end TourDecomposition.Quartet
