import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
Finite-set lemmas for rooted clusters in a laminar family.
All results use explicit `Finset` membership without a tree type.
-/

namespace RootedClusters

variable {V : Type*}

/-- In a laminar family, two members are nested or disjoint. -/
def Laminar (F : Finset (Finset V)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- A cluster contains `a` and `b` but excludes `c`. -/
def close (F : Finset (Finset V)) (a b c : V) : Prop :=
  ∃ A ∈ F, a ∈ A ∧ b ∈ A ∧ c ∉ A

instance instDecidableClose [DecidableEq V] (F : Finset (Finset V)) (a b c : V) :
    Decidable (close F a b c) := by
  unfold close
  infer_instance

private theorem laminar_comparable {F : Finset (Finset V)} (hF : Laminar F)
    {A B : Finset V} (hA : A ∈ F) (hB : B ∈ F) {x : V} (hxA : x ∈ A) (hxB : x ∈ B) :
    A ⊆ B ∨ B ⊆ A := by
  rcases hF A hA B hB with hAB | hBA | hdisj
  · exact Or.inl hAB
  · exact Or.inr hBA
  · exact False.elim (Finset.disjoint_left.mp hdisj hxA hxB)

private theorem laminar_subset_of_mem_not_mem {F : Finset (Finset V)} (hF : Laminar F)
    {A B : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    {x y : V} (hxA : x ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) (hyA : y ∉ A) :
    A ⊆ B := by
  rcases laminar_comparable hF hA hB hxA hxB with hAB | hBA
  · exact hAB
  · exact False.elim (hyA (hBA hyB))

/-- `close` is symmetric in its first two elements. -/
theorem close_symm {F : Finset (Finset V)} {a b c : V}
    (h : close F a b c) : close F b a c := by
  rcases h with ⟨A, hA, ha, hb, hc⟩
  exact ⟨A, hA, hb, ha, hc⟩

/-- `close F a b c` is equivalent to `close F b a c`. -/
theorem close_comm {F : Finset (Finset V)} {a b c : V} :
    close F a b c ↔ close F b a c :=
  ⟨close_symm, close_symm⟩

/-- A laminar family cannot select two different pairs for the same triple. -/
theorem close_exclusive {F : Finset (Finset V)} (hF : Laminar F) {a b c : V}
    (h : close F a b c) : ¬ close F a c b ∧ ¬ close F b c a := by
  have not_swap : ∀ {x y z : V}, close F x y z → ¬ close F x z y := by
    intro x y z hxy hxz
    rcases hxy with ⟨A, hA, hxA, hyA, hzA⟩
    rcases hxz with ⟨B, hB, hxB, hzB, hyB⟩
    exact hyB (laminar_subset_of_mem_not_mem hF hA hB hxA hxB hzB hzA hyA)
  exact ⟨not_swap h, not_swap (close_symm h)⟩

/-- In a laminar family, `close F a b c` and `close F a c d` give
`close F a b d` and `close F b c d`. -/
theorem close_trans {F : Finset (Finset V)} (hF : Laminar F) {a b c d : V}
    (habc : close F a b c) (hacd : close F a c d) :
    close F a b d ∧ close F b c d := by
  rcases habc with ⟨A, hA, haA, hbA, hcA⟩
  rcases hacd with ⟨B, hB, haB, hcB, hdB⟩
  have hbB : b ∈ B := laminar_subset_of_mem_not_mem hF hA hB haA haB hcB hcA hbA
  exact ⟨⟨B, hB, haB, hbB, hdB⟩, ⟨B, hB, hbB, hcB, hdB⟩⟩

/-- In a laminar family, `close F a b c` and `close F a d c` give `close F b d c`. -/
theorem close_join {F : Finset (Finset V)} (hF : Laminar F) {a b c d : V}
    (habc : close F a b c) (hadc : close F a d c) :
    close F b d c := by
  rcases habc with ⟨A, hA, haA, hbA, hcA⟩
  rcases hadc with ⟨B, hB, haB, hdB, hcB⟩
  rcases laminar_comparable hF hA hB haA haB with hAB | hBA
  · exact ⟨B, hB, hAB hbA, hdB, hcB⟩
  · exact ⟨A, hA, hbA, hBA hdB, hcA⟩

/-- A single cluster contains `a` and `b` and excludes `c` and `d`. -/
theorem close_single_set {F : Finset (Finset V)} (hF : Laminar F) {a b c d : V}
    (habc : close F a b c) (habd : close F a b d) :
    ∃ A ∈ F, a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A := by
  rcases habc with ⟨A, hA, haA, hbA, hcA⟩
  rcases habd with ⟨B, hB, haB, hbB, hdB⟩
  rcases laminar_comparable hF hA hB haA haB with hAB | hBA
  · exact ⟨A, hA, haA, hbA, hcA, fun hdA => hdB (hAB hdA)⟩
  · exact ⟨B, hB, haB, hbB, fun hcB => hcA (hBA hcB), hdB⟩

/-- For a nonsingleton cluster there is a pair with no smaller cluster that contains it. -/
theorem exists_spanning_pair [DecidableEq V] {F : Finset (Finset V)} (hF : Laminar F)
    {S C : Finset V} (hnonempty : ∀ A ∈ F, A.Nonempty)
    (hsing : ∀ x ∈ S, {x} ∈ F) (hCS : C ⊆ S) (hcard : 1 < C.card) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ∀ A ∈ F, A ⊂ C → ¬ (a ∈ A ∧ b ∈ A) := by
  let P : Finset (Finset V) := F.filter (fun A => A ⊂ C)
  obtain ⟨x, hxC, y, hyC, hxy⟩ := Finset.one_lt_card.mp hcard
  have hPne : P.Nonempty := by
    refine ⟨{x}, Finset.mem_filter.mpr ⟨hsing x (hCS hxC), ?_⟩⟩
    rw [Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr hxC)]
    exact ⟨y, hyC, by simp [Ne.symm hxy]⟩
  obtain ⟨M, hMP, hMmax⟩ := Finset.exists_max_image P Finset.card hPne
  obtain ⟨hMF, hMC⟩ := Finset.mem_filter.mp hMP
  obtain ⟨a, haM⟩ := hnonempty M hMF
  obtain ⟨b, hbC, hbM⟩ := Finset.exists_of_ssubset hMC
  refine ⟨a, hMC.1 haM, b, hbC, ?_, ?_⟩
  · intro hab
    exact hbM (hab ▸ haM)
  · intro A hAF hAC ⟨haA, hbA⟩
    have hMA : M ⊆ A := laminar_subset_of_mem_not_mem hF hMF hAF haM haA hbA hbM
    have hMssA : M ⊂ A := (Finset.ssubset_iff_of_subset hMA).mpr ⟨b, hbA, hbM⟩
    have hlt : M.card < A.card := Finset.card_lt_card hMssA
    have hle : A.card ≤ M.card := hMmax A (Finset.mem_filter.mpr ⟨hAF, hAC⟩)
    exact Nat.not_lt_of_ge hle hlt

/-- The triple tests for a specified pair determine cluster membership. -/
theorem mem_cluster_reconstruct {F : Finset (Finset V)} (hF : Laminar F)
    {S C : Finset V} (hC : C ∈ F) (hCS : C ⊆ S) {a b : V}
    (ha : a ∈ C) (hb : b ∈ C)
    (hmin : ∀ A ∈ F, A ⊂ C → ¬ (a ∈ A ∧ b ∈ A)) (z : V) :
    z ∈ C ↔ z = a ∨ z = b ∨ (z ∈ S ∧ ¬ close F a b z) := by
  constructor
  · intro hzC
    refine Or.inr (Or.inr ⟨hCS hzC, ?_⟩)
    rintro ⟨A, hAF, haA, hbA, hzA⟩
    have hAC : A ⊆ C := laminar_subset_of_mem_not_mem hF hAF hC haA ha hzC hzA
    have hAssC : A ⊂ C := (Finset.ssubset_iff_of_subset hAC).mpr ⟨z, hzC, hzA⟩
    exact hmin A hAF hAssC ⟨haA, hbA⟩
  · rintro (rfl | rfl | ⟨_, hnc⟩)
    · exact ha
    · exact hb
    · by_contra hzC
      exact hnc ⟨C, hC, ha, hb, hzC⟩

/-- A pair with no smaller cluster identifies the full cluster. -/
theorem cluster_reconstruct [DecidableEq V] {F : Finset (Finset V)} (hF : Laminar F)
    {S C : Finset V} (hC : C ∈ F) (hCS : C ⊆ S) {a b : V}
    (ha : a ∈ C) (hb : b ∈ C)
    (hmin : ∀ A ∈ F, A ⊂ C → ¬ (a ∈ A ∧ b ∈ A)) :
    C = {a, b} ∪ S.filter (fun z => ¬ close F a b z) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, or_assoc]
  exact mem_cluster_reconstruct hF hC hCS ha hb hmin z

private theorem subset_of_close_iff [DecidableEq V] {S : Finset V} {F G : Finset (Finset V)}
    (hF : Laminar F) (hG : Laminar G)
    (hFsub : ∀ A ∈ F, A.Nonempty ∧ A ⊆ S)
    (hGsub : ∀ B ∈ G, B ⊆ S)
    (hFsing : ∀ x ∈ S, {x} ∈ F)
    (hGsing : ∀ x ∈ S, {x} ∈ G)
    (hGS : S ∈ G)
    (hclose : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ≠ b → a ≠ c → b ≠ c → (close F a b c ↔ close G a b c)) :
    F ⊆ G := by
  intro C hCF
  obtain ⟨hCne, hCS⟩ := hFsub C hCF
  by_cases hcard : 1 < C.card
  · obtain ⟨a, haC, b, hbC, hab, hminC⟩ :=
      exists_spanning_pair hF (fun A hA => (hFsub A hA).1) hFsing hCS hcard
    have haS : a ∈ S := hCS haC
    have hbS : b ∈ S := hCS hbC
    let Q : Finset (Finset V) := G.filter (fun B => a ∈ B ∧ b ∈ B)
    have hQne : Q.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hGS, haS, hbS⟩⟩
    obtain ⟨D, hDQ, hDmin⟩ := Finset.exists_min_image Q Finset.card hQne
    obtain ⟨hDG, haD, hbD⟩ := Finset.mem_filter.mp hDQ
    have hminD : ∀ B ∈ G, B ⊂ D → ¬ (a ∈ B ∧ b ∈ B) := by
      intro B hBG hBD hmem
      have hle : D.card ≤ B.card := hDmin B (Finset.mem_filter.mpr ⟨hBG, hmem⟩)
      exact Nat.not_lt_of_ge hle (Finset.card_lt_card hBD)
    have hCD : C = D := by
      ext z
      rw [mem_cluster_reconstruct hF hCF hCS haC hbC hminC z,
        mem_cluster_reconstruct hG hDG (hGsub D hDG) haD hbD hminD z]
      by_cases hza : z = a
      · simp [hza]
      by_cases hzb : z = b
      · simp [hzb]
      simp only [hza, hzb, false_or]
      exact and_congr_right fun hzS =>
        not_congr (hclose a haS b hbS z hzS hab (Ne.symm hza) (Ne.symm hzb))
    exact hCD ▸ hDG
  · have hcard1 : C.card = 1 :=
      Nat.le_antisymm (Nat.le_of_not_lt hcard) (Finset.card_pos.mpr hCne)
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
    exact hGsing x (hCS (Finset.mem_singleton_self x))

/-- Two laminar families of nonempty clusters contain the root and each singleton.
If the triple tests agree, the families are equal. -/
theorem eq_of_close_eq [DecidableEq V] {S : Finset V} {F G : Finset (Finset V)}
    (hF : Laminar F) (hG : Laminar G)
    (hFsub : ∀ A ∈ F, A.Nonempty ∧ A ⊆ S)
    (hGsub : ∀ B ∈ G, B.Nonempty ∧ B ⊆ S)
    (hFsing : ∀ x ∈ S, {x} ∈ F)
    (hGsing : ∀ x ∈ S, {x} ∈ G)
    (hFS : S ∈ F) (hGS : S ∈ G)
    (hclose : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ≠ b → a ≠ c → b ≠ c → (close F a b c ↔ close G a b c)) :
    F = G := by
  refine Finset.Subset.antisymm ?_ ?_
  · exact subset_of_close_iff hF hG hFsub (fun B hB => (hGsub B hB).2) hFsing hGsing hGS hclose
  · refine subset_of_close_iff hG hF hGsub (fun A hA => (hFsub A hA).2) hGsing hFsing hFS ?_
    intro a ha b hb c hc hab hac hbc
    exact (hclose a ha b hb c hc hab hac hbc).symm

#print axioms close_symm
#print axioms close_comm
#print axioms close_exclusive
#print axioms close_trans
#print axioms close_join
#print axioms close_single_set
#print axioms exists_spanning_pair
#print axioms mem_cluster_reconstruct
#print axioms cluster_reconstruct
#print axioms eq_of_close_eq

end RootedClusters
