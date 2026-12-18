import TourCertificate
import TourArcs
import DirectedProjection

/-!
# Exterior edges of lifted tours

A tour mixture on two markers and the exterior of a shore extends to the full vertex set.
-/

namespace FractionalCuts

open Finset Set TSPRealTours TourHull TourCertificate

noncomputable section

section Exterior

variable {V : Type} [Fintype V] [DecidableEq V]

private def exteriorMap (S : Finset V) (s₀ s₁ : V) :
    Fin 2 ⊕ {v // v ∉ S} → V
  | .inl i => if i = 0 then s₀ else s₁
  | .inr v => v

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem exteriorMap_zero (S : Finset V) (s₀ s₁ : V) :
    exteriorMap S s₀ s₁ (.inl (0 : Fin 2)) = s₀ := by
  simp [exteriorMap]

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem exteriorMap_one (S : Finset V) (s₀ s₁ : V) :
    exteriorMap S s₀ s₁ (.inl (1 : Fin 2)) = s₁ := by
  simp [exteriorMap]

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem exteriorMap_outside (S : Finset V) (s₀ s₁ : V)
    (v : {v // v ∉ S}) : exteriorMap S s₀ s₁ (.inr v) = v := rfl

omit [Fintype V] [DecidableEq V] in
private theorem exteriorMap_injective (S : Finset V) {s₀ s₁ : V}
    (hs₀ : s₀ ∈ S) (hs₁ : s₁ ∈ S) (hne : s₀ ≠ s₁) :
    Function.Injective (exteriorMap S s₀ s₁) := by
  intro u v huv
  rcases u with i | u <;> rcases v with j | v
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · simp only [exteriorMap_zero, exteriorMap_outside] at huv
      exact (v.2 (huv ▸ hs₀)).elim
    · simp only [exteriorMap_one, exteriorMap_outside] at huv
      exact (v.2 (huv ▸ hs₁)).elim
  · fin_cases j
    · simp only [exteriorMap_zero, exteriorMap_outside] at huv
      exact (u.2 (huv.symm ▸ hs₀)).elim
    · simp only [exteriorMap_one, exteriorMap_outside] at huv
      exact (u.2 (huv.symm ▸ hs₁)).elim
  · exact congrArg Sum.inr (Subtype.ext huv)

omit [Fintype V] in
private theorem exteriorMap_edge (S : Finset V) {s₀ s₁ : V}
    (hs₀ : s₀ ∈ S) (hs₁ : s₁ ∈ S) (hne : s₀ ≠ s₁)
    (a b u v : Fin 2 ⊕ {v // v ∉ S}) :
    edgeInd (exteriorMap S s₀ s₁ a) (exteriorMap S s₀ s₁ b)
        (exteriorMap S s₀ s₁ u) (exteriorMap S s₀ s₁ v) =
      edgeInd a b u v := by
  have hf := exteriorMap_injective S hs₀ hs₁ hne
  simp only [edgeInd, hf.eq_iff]

omit [Fintype V] in
private theorem mapped_endpoint_not_inserted (S : Finset V) {s₀ s₁ : V}
    (a : Fin 2 ⊕ {v // v ∉ S}) (ha : a ≠ .inl (0 : Fin 2))
    {u : V} (hu : u ∈ S.erase s₁) : u ≠ exteriorMap S s₀ s₁ a := by
  rcases a with i | a
  · fin_cases i
    · exact (ha rfl).elim
    · simpa only [exteriorMap_one] using (mem_erase.mp hu).1
  · intro h
    apply a.2
    change u = (a : V) at h
    rw [← h]
    exact (mem_erase.mp hu).2

omit [Fintype V] in
private theorem edgeInd_from_inserted_zero (S : Finset V) {s₀ s₁ : V}
    (a b : Fin 2 ⊕ {v // v ∉ S})
    (ha : a ≠ .inl (0 : Fin 2)) (hb : b ≠ .inl (0 : Fin 2))
    {u : V} (hu : u ∈ S.erase s₁) (w : V) :
    edgeInd (exteriorMap S s₀ s₁ a) (exteriorMap S s₀ s₁ b) u w = 0 := by
  have hua := mapped_endpoint_not_inserted S (s₀ := s₀) (s₁ := s₁) a ha hu
  have hub := mapped_endpoint_not_inserted S (s₀ := s₀) (s₁ := s₁) b hb hu
  simp [edgeInd, hua, hub]

omit [Fintype V] in
private theorem pathCost_internal_prefix (S : Finset V) {s₀ s₁ : V}
    (a b : Fin 2 ⊕ {v // v ∉ S})
    (ha : a ≠ .inl (0 : Fin 2)) (hb : b ≠ .inl (0 : Fin 2))
    {p q : V} (hp : p ∈ S.erase s₁) (hq : q ∈ S.erase s₁) (e : List V)
    (he : ∀ v ∈ e, v ∈ S.erase s₁) (l : List V) (z : V) :
    pathCost (edgeInd (exteriorMap S s₀ s₁ a) (exteriorMap S s₀ s₁ b))
        p (e ++ l) z =
      pathCost (edgeInd (exteriorMap S s₀ s₁ a) (exteriorMap S s₀ s₁ b))
        q l z := by
  induction e generalizing p with
  | nil =>
      cases l with
      | nil => simp [pathCost, edgeInd_from_inserted_zero S a b ha hb hp,
          edgeInd_from_inserted_zero S a b ha hb hq]
      | cons v l => simp [pathCost, edgeInd_from_inserted_zero S a b ha hb hp,
          edgeInd_from_inserted_zero S a b ha hb hq]
  | cons v e ih =>
      have hv : v ∈ S.erase s₁ := he v (by simp)
      have he' : ∀ w ∈ e, w ∈ S.erase s₁ := by
        intro w hw
        exact he w (by simp [hw])
      simp only [List.cons_append, pathCost]
      rw [edgeInd_from_inserted_zero S a b ha hb hp]
      simp only [zero_add]
      exact ih hv he'

private def insertedInterior (S : Finset V) (s₀ s₁ : V) : List V :=
  (S.erase s₀ |>.erase s₁).toList

omit [Fintype V] in
private theorem insertedInterior_isTour (S : Finset V) {s₀ s₁ : V}
    (hs₀ : s₀ ∈ S) (hs₁ : s₁ ∈ S) (hne : s₀ ≠ s₁)
    {l : List (Fin 2 ⊕ {v // v ∉ S})} (ht : IsTour (.inl (0 : Fin 2)) l) :
    IsTour s₀ (insertedInterior S s₀ s₁ ++ l.map (exteriorMap S s₀ s₁)) := by
  have hf := exteriorMap_injective S hs₀ hs₁ hne
  have hextra : (insertedInterior S s₀ s₁).Nodup := Finset.nodup_toList _
  have hmap : (l.map (exteriorMap S s₀ s₁)).Nodup := ht.1.map hf
  have hdisjoint : List.Disjoint (insertedInterior S s₀ s₁)
      (l.map (exteriorMap S s₀ s₁)) := by
    rw [List.disjoint_left]
    intro v hvextra hvmap
    have hvS : v ∈ S := by
      have h : v ≠ s₁ ∧ v ≠ s₀ ∧ v ∈ S := by
        simpa [insertedInterior] using hvextra
      exact h.2.2
    obtain ⟨w, hw, hwv⟩ := List.mem_map.mp hvmap
    rcases w with i | w
    · fin_cases i <;> simp_all [insertedInterior]
    · rw [← hwv] at hvS
      exact w.2 hvS
  refine ⟨List.nodup_append.mpr ⟨hextra, hmap, hdisjoint⟩, ?_, ?_⟩
  · intro hm
    rw [List.mem_append] at hm
    rcases hm with hm | hm
    · simp [insertedInterior] at hm
    ·
      obtain ⟨w, hw, heq⟩ := List.mem_map.mp hm
      have : w = .inl (0 : Fin 2) := hf (heq.trans (exteriorMap_zero S s₀ s₁).symm)
      exact ht.2.1 (this ▸ hw)
  · intro v
    by_cases hv₀ : v = s₀
    · exact Or.inl hv₀
    right
    by_cases hvS : v ∈ S
    · by_cases hv₁ : v = s₁
      · have hm : (.inl (1 : Fin 2)) ∈ l :=
          (ht.2.2 (.inl (1 : Fin 2))).resolve_left (by norm_num)
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, by simp [hv₁]⟩)
      · apply List.mem_append_left
        simp [insertedInterior, hvS, hv₀, hv₁]
    · have hm : (.inr ⟨v, hvS⟩) ∈ l :=
          (ht.2.2 (.inr ⟨v, hvS⟩)).resolve_left (by simp)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)

omit [Fintype V] in
private theorem insertedInterior_edges (S : Finset V) {s₀ s₁ : V}
    (hs₀ : s₀ ∈ S) (hs₁ : s₁ ∈ S) (hne : s₀ ≠ s₁)
    (l : List (Fin 2 ⊕ {v // v ∉ S}))
    (a b : Fin 2 ⊕ {v // v ∉ S})
    (ha : a ≠ .inl (0 : Fin 2)) (hb : b ≠ .inl (0 : Fin 2)) :
    tourEdge s₀ (insertedInterior S s₀ s₁ ++ l.map (exteriorMap S s₀ s₁))
        (exteriorMap S s₀ s₁ a) (exteriorMap S s₀ s₁ b) =
      tourEdge (.inl (0 : Fin 2)) l a b := by
  have hs₀' : s₀ ∈ S.erase s₁ := mem_erase.mpr ⟨hne, hs₀⟩
  have hextra : ∀ v ∈ insertedInterior S s₀ s₁, v ∈ S.erase s₁ := by
    intro v hv
    have h : v ≠ s₁ ∧ v ≠ s₀ ∧ v ∈ S := by
      simpa [insertedInterior] using hv
    exact mem_erase.mpr ⟨h.1, h.2.2⟩
  unfold tourEdge
  rw [pathCost_internal_prefix S a b ha hb hs₀' hs₀' _ hextra]
  change pathCost
      (edgeInd (exteriorMap S s₀ s₁ a) (exteriorMap S s₀ s₁ b))
      (exteriorMap S s₀ s₁ (.inl 0)) (l.map (exteriorMap S s₀ s₁))
        (exteriorMap S s₀ s₁ (.inl 0)) = _
  rw [DirectedProjection.pathCost_map]
  apply congrArg (fun c : (Fin 2 ⊕ {v // v ∉ S}) →
      (Fin 2 ⊕ {v // v ∉ S}) → ℝ => pathCost c (.inl 0) l (.inl 0))
  funext u v
  exact exteriorMap_edge S hs₀ hs₁ hne a b u v

private theorem point_lift_exterior (r : V) (S : Finset V) {s₀ s₁ : V}
    (hS : 3 ≤ S.card)
    (hs₀ : s₀ ∈ S) (hs₁ : s₁ ∈ S) (hne : s₀ ≠ s₁)
    {y : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) → ℝ}
    (hy : y ∈ points (.inl (0 : Fin 2))) :
    ∃ z ∈ points r, ∀ a b : Fin 2 ⊕ {v // v ∉ S},
      a ≠ .inl (0 : Fin 2) → b ≠ .inl (0 : Fin 2) →
        z (exteriorMap S s₀ s₁ a) (exteriorMap S s₀ s₁ b) = y a b := by
  obtain ⟨l, ht, hcost⟩ := hy.2.2
  have hfull := insertedInterior_isTour S hs₀ hs₁ hne ht
  obtain ⟨m, hm, hcost'⟩ := SelectedCutTours.reanchor r s₀ hfull
  have hedge : tourEdge r m = tourEdge s₀ (insertedInterior S s₀ s₁ ++
      l.map (exteriorMap S s₀ s₁)) := funext fun a => funext fun b => hcost' (edgeInd a b)
  let z := tourEdge r m
  have hn : 3 ≤ Fintype.card V :=
    by
      have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
      omega
  refine ⟨z, tourEdge_mem_points hn hm, ?_⟩
  intro a b ha hb
  change tourEdge r m (exteriorMap S s₀ s₁ a) (exteriorMap S s₀ s₁ b) = y a b
  rw [congrFun (congrFun hedge (exteriorMap S s₀ s₁ a))
    (exteriorMap S s₀ s₁ b)]
  rw [insertedInterior_edges S hs₀ hs₁ hne _ _ _ ha hb]
  unfold tourEdge
  rw [← hcost (edgeInd a b) (edgeInd_symm _ _)]
  exact (CutObjectives.objective_edge_value hy.1.symm _ _)

/-- A tour mixture extends while the second marker stays at its selected shore vertex. -/
theorem lift_exterior (r : V) (S : Finset V) (hS : 3 ≤ S.card)
    (v : V) (hv : v ∈ S)
    {x : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) → ℝ}
    (hx : x ∈ convexHull ℝ (points (.inl (0 : Fin 2)))) :
    ∃ z ∈ convexHull ℝ (points r),
      (∀ a b : {v // v ∉ S}, z a b = x (.inr a) (.inr b)) ∧
      (∀ b : {v // v ∉ S}, z v b = x (.inl 1) (.inr b)) := by
  have herase : (S.erase v).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hv]
    omega
  obtain ⟨s₀, hs₀erase⟩ := herase
  have hs₀ : s₀ ∈ S := (mem_erase.mp hs₀erase).2
  have hne : s₀ ≠ v := (mem_erase.mp hs₀erase).1
  rw [mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨I, hI, w, y, hw, hsum, hy, hxy⟩ := hx
  have hlift : ∀ i : I, ∃ z ∈ points r,
      ∀ a b : Fin 2 ⊕ {v // v ∉ S},
        a ≠ .inl (0 : Fin 2) → b ≠ .inl (0 : Fin 2) →
          z (exteriorMap S s₀ v a) (exteriorMap S s₀ v b) = y i a b := by
    intro i
    exact point_lift_exterior r S hS hs₀ hv hne (hy i)
  choose z hzpoint hzedge using hlift
  let Z := ∑ i, w i • z i
  refine ⟨Z, mem_convexHull_of_exists_fintype w z hw hsum hzpoint rfl, ?_⟩
  constructor
  · intro a b
    change (∑ i, w i • z i) a b = x (.inr a) (.inr b)
    have heq := congrFun (congrFun hxy (.inr a)) (.inr b)
    have hedge (i : I) : z i a b = y i (.inr a) (.inr b) :=
      hzedge i (.inr a) (.inr b) (by simp) (by simp)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hedge] using heq
  · intro b
    change (∑ i, w i • z i) v b = x (.inl 1) (.inr b)
    have heq := congrFun (congrFun hxy (.inl 1)) (.inr b)
    have hedge (i : I) : z i v b = y i (.inl 1) (.inr b) :=
      hzedge i (.inl 1) (.inr b) (by norm_num) (by simp)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hedge] using heq

#print axioms lift_exterior

end Exterior

end

end FractionalCuts
