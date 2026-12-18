import RankCounts

namespace TourDecomposition

open Finset TreeBalance

variable {V : Type*} [LinearOrder V] [Fintype V]

def dirtyPairWeight (D : Finset V) : ℕ :=
  ∑ s ∈ D.powerset, ∑ t ∈ D.powerset, 2 ^ (symmDiff s t).card

omit [Fintype V] in
theorem dirtyPairWeight_eq (D : Finset V) : dirtyPairWeight D = 6 ^ D.card := by
  induction D using Finset.induction_on with
  | empty => simp [dirtyPairWeight]
  | @insert a D ha ih =>
      let P := D.powerset
      let I := P.image (insert a)
      have hnot {s : Finset V} (hs : s ∈ P) : a ∉ s := by
        intro has
        exact ha ((mem_powerset.mp hs) has)
      have hinj : ∀ s ∈ P, ∀ t ∈ P, insert a s = insert a t → s = t := by
        intro s hs t ht hst
        have herase := congrArg (fun u : Finset V => u.erase a) hst
        simpa [hnot hs, hnot ht] using herase
      have hdis : Disjoint P I := by
        rw [Finset.disjoint_left]
        intro s hs hsi
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hsi
        exact hnot hs (mem_insert_self a t)
      have hleft (s t : Finset V) (hs : s ∈ P) (ht : t ∈ P) :
          2 ^ (symmDiff (insert a s) t).card =
            2 * 2 ^ (symmDiff s t).card := by
        have hmem : a ∉ symmDiff s t := by
          simp only [mem_symmDiff]
          intro h
          rcases h with h | h
          · exact hnot hs h.1
          · exact hnot ht h.1
        rw [show symmDiff (insert a s) t = insert a (symmDiff s t) by
          ext x
          by_cases hxa : x = a
          · subst x
            simp only [mem_symmDiff,mem_insert]
            simp [hnot hs,hnot ht]
          · simp [mem_symmDiff, hxa]]
        rw [card_insert_of_not_mem hmem, pow_succ]
        omega
      have hright (s t : Finset V) (hs : s ∈ P) (ht : t ∈ P) :
          2 ^ (symmDiff s (insert a t)).card =
            2 * 2 ^ (symmDiff s t).card := by
        rw [symmDiff_comm]
        rw [hleft t s ht hs]
        rw [symmDiff_comm s t]
      have hboth (s t : Finset V) (hs : s ∈ P) (ht : t ∈ P) :
          2 ^ (symmDiff (insert a s) (insert a t)).card =
            2 ^ (symmDiff s t).card := by
        congr 2
        ext x
        by_cases hxa : x = a
        · subst x
          simp only [mem_symmDiff,mem_insert]
          simp [hnot hs,hnot ht]
        · simp [mem_symmDiff, hxa]
      have hL : (∑ s ∈ P, ∑ t ∈ P, 2 ^ (symmDiff (insert a s) t).card) =
          2 * dirtyPairWeight D := by
        rw [dirtyPairWeight]
        calc
          (∑ s ∈ P, ∑ t ∈ P, 2 ^ (symmDiff (insert a s) t).card) =
              ∑ s ∈ P, ∑ t ∈ P, 2 * 2 ^ (symmDiff s t).card := by
                apply sum_congr rfl
                intro s hs
                apply sum_congr rfl
                intro t ht
                exact hleft s t hs ht
          _ = 2 * ∑ s ∈ P, ∑ t ∈ P, 2 ^ (symmDiff s t).card := by
            simp [Finset.mul_sum]
      have hR : (∑ s ∈ P, ∑ t ∈ P, 2 ^ (symmDiff s (insert a t)).card) =
          2 * dirtyPairWeight D := by
        rw [dirtyPairWeight]
        calc
          (∑ s ∈ P, ∑ t ∈ P, 2 ^ (symmDiff s (insert a t)).card) =
              ∑ s ∈ P, ∑ t ∈ P, 2 * 2 ^ (symmDiff s t).card := by
                apply sum_congr rfl
                intro s hs
                apply sum_congr rfl
                intro t ht
                exact hright s t hs ht
          _ = 2 * ∑ s ∈ P, ∑ t ∈ P, 2 ^ (symmDiff s t).card := by
            simp [Finset.mul_sum]
      have hB : (∑ s ∈ P, ∑ t ∈ P,
          2 ^ (symmDiff (insert a s) (insert a t)).card) = dirtyPairWeight D := by
        rw [dirtyPairWeight]
        calc
          (∑ s ∈ P, ∑ t ∈ P,
              2 ^ (symmDiff (insert a s) (insert a t)).card) =
              ∑ s ∈ P, ∑ t ∈ P, 2 ^ (symmDiff s t).card := by
                apply sum_congr rfl
                intro s hs
                apply sum_congr rfl
                intro t ht
                exact hboth s t hs ht
          _ = ∑ s ∈ P, ∑ t ∈ P, 2 ^ (symmDiff s t).card := rfl
      rw [dirtyPairWeight, powerset_insert]
      change (∑ s ∈ P ∪ I, ∑ t ∈ P ∪ I, 2 ^ (symmDiff s t).card) = _
      simp_rw [sum_union hdis]
      dsimp only [I]
      simp_rw [sum_image hinj]
      simp_rw [sum_add_distrib]
      rw [hL, hR, hB, card_insert_of_not_mem ha, pow_succ]
      dsimp only [P]
      change dirtyPairWeight D + 2 * dirtyPairWeight D +
        (2 * dirtyPairWeight D + dirtyPairWeight D) = 6 ^ D.card * 6
      rw [ih]
      ring

def portCode (D : Finset V) (p : Finset V × Finset V) :
    (Finset V × Finset V) × (Finset V × Finset V) :=
  ((p.1 ∩ D, p.2 ∩ D), (p.1 \ D, p.2 \ D))

def portCodes (D : Finset V) :
    Finset ((Finset V × Finset V) × (Finset V × Finset V)) :=
  (D.powerset ×ˢ D.powerset) ×ˢ (Clean.smallSets ×ˢ Clean.smallSets)

def portCodeWeight
    (z : (Finset V × Finset V) × (Finset V × Finset V)) : ℕ :=
  4 * 2 ^ (symmDiff z.1.1 z.1.2).card

omit [Fintype V] in
theorem portCode_injective (D : Finset V) : Function.Injective (portCode D) := by
  intro p q hpq
  apply Prod.ext
  · ext x
    have hd := congrArg (fun z => x ∈ z.1.1) hpq
    have hc := congrArg (fun z => x ∈ z.2.1) hpq
    by_cases hx : x ∈ D
    · simpa [portCode, hx] using hd
    · simpa [portCode, hx] using hc
  · ext x
    have hd := congrArg (fun z => x ∈ z.1.2) hpq
    have hc := congrArg (fun z => x ∈ z.2.2) hpq
    by_cases hx : x ∈ D
    · simpa [portCode, hx] using hd
    · simpa [portCode, hx] using hc

theorem portCode_mem (D : Finset V) {p : Finset V × Finset V}
    (hp : p ∈ GlobalPorts.pools (fun _ => D) C) : portCode D p ∈ portCodes D := by
  rw [GlobalPorts.pools, mem_product, GlobalPorts.mem_portSets,
    GlobalPorts.mem_portSets] at hp
  rw [portCode, portCodes, mem_product, mem_product, mem_product]
  exact ⟨⟨mem_powerset.mpr inter_subset_right,
    mem_powerset.mpr inter_subset_right⟩,
    ⟨(Clean.mem_smallSets _).mpr hp.1, (Clean.mem_smallSets _).mpr hp.2⟩⟩

omit [Fintype V] in
theorem port_weight_le_code (D : Finset V) (p : Finset V × Finset V)
    (h₁ : (p.1 \ D).card ≤ 1) (h₂ : (p.2 \ D).card ≤ 1) :
    2 ^ (symmDiff p.1 p.2).card ≤ portCodeWeight (portCode D p) := by
  have hsub : symmDiff p.1 p.2 ⊆
      symmDiff (p.1 ∩ D) (p.2 ∩ D) ∪ ((p.1 \ D) ∪ (p.2 \ D)) := by
    intro x hx
    simp only [mem_symmDiff] at hx
    simp only [mem_union,mem_symmDiff,mem_inter,mem_sdiff]
    rcases hx with hx | hx
    · by_cases hD : x ∈ D
      · exact Or.inl (Or.inl ⟨⟨hx.1,hD⟩,fun h => hx.2 h.1⟩)
      · exact Or.inr (Or.inl ⟨hx.1,hD⟩)
    · by_cases hD : x ∈ D
      · exact Or.inl (Or.inr ⟨⟨hx.1,hD⟩,fun h => hx.2 h.1⟩)
      · exact Or.inr (Or.inr ⟨hx.1,hD⟩)
  have hclean : ((p.1 \ D) ∪ (p.2 \ D)).card ≤ 2 := by
    exact (card_union_le _ _).trans (by omega)
  have hcard : (symmDiff p.1 p.2).card ≤
      (symmDiff (p.1 ∩ D) (p.2 ∩ D)).card + 2 :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hclean _))
  unfold portCodeWeight portCode
  calc
    2 ^ (symmDiff p.1 p.2).card ≤
        2 ^ ((symmDiff (p.1 ∩ D) (p.2 ∩ D)).card + 2) :=
      Nat.pow_le_pow_right (by omega) hcard
    _ = 4 * 2 ^ (symmDiff (p.1 ∩ D) (p.2 ∩ D)).card := by
      rw [pow_add]
      norm_num
      ring

theorem sum_portCodeWeight (D : Finset V) :
    ∑ z ∈ portCodes D, portCodeWeight z =
      4 * dirtyPairWeight D * (Clean.smallSets : Finset (Finset V)).card ^ 2 := by
  rw [portCodes, sum_product]
  unfold portCodeWeight
  rw [dirtyPairWeight]
  simp [Finset.sum_product, pow_two]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro t ht
  ring

/-- The weighted sum of all global port states is at most the `6^k` bound. -/
theorem weighted_global_pools_le (D : Finset V) {k : ℕ} (hk : D.card ≤ k) (C : Finset V) :
    (∑ p ∈ GlobalPorts.pools (fun _ => D) C, 2 ^ (symmDiff p.1 p.2).card) ≤
      4 * 6 ^ k * (Fintype.card V + 1) ^ 2 := by
  let P := GlobalPorts.pools (fun _ => D) C
  calc
    (∑ p ∈ P, 2 ^ (symmDiff p.1 p.2).card) ≤
        ∑ p ∈ P, portCodeWeight (portCode D p) := by
      apply sum_le_sum
      intro p hp
      change p ∈ GlobalPorts.pools (fun _ => D) C at hp
      rw [GlobalPorts.pools, mem_product, GlobalPorts.mem_portSets,
        GlobalPorts.mem_portSets] at hp
      exact port_weight_le_code D p hp.1 hp.2
    _ = ∑ z ∈ P.image (portCode D), portCodeWeight z := by
      rw [sum_image (fun p hp q hq h => portCode_injective D h)]
    _ ≤ ∑ z ∈ portCodes D, portCodeWeight z := by
      apply sum_le_sum_of_subset
      intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      change p ∈ GlobalPorts.pools (fun _ => D) C at hp
      exact portCode_mem D hp
    _ = 4 * 6 ^ D.card * (Clean.smallSets : Finset (Finset V)).card ^ 2 := by
      rw [sum_portCodeWeight, dirtyPairWeight_eq]
    _ ≤ 4 * 6 ^ k * (Fintype.card V + 1) ^ 2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 4
        (Nat.pow_le_pow_right (by omega) hk))
        (Nat.pow_le_pow_left (Clean.smallSets_card_le) 2)

omit [Fintype V] in
theorem boundaryCoordinateCount_le_symmDiff (r : V) (p : Finset V × Finset V) :
    boundaryCoordinateCount r p ≤ 2 ^ (symmDiff p.1 p.2).card := by
  unfold boundaryCoordinateCount rankBoundary
  apply Nat.pow_le_pow_right (by omega)
  have hcard := card_insert_le r (symmDiff p.1 p.2)
  omega

/-- The global rank reduction keeps at most the weighted sum of its port states. -/
theorem weighted_rankRetain_global_card (D : Finset V) {k : ℕ} (hk : D.card ≤ k)
    (q : V → V → ℚ) (r : V) (C : Finset V) (R : Finset (Finset (V × V))) :
    (rankRetain q r (GlobalPorts.pass fun _ => D) C R).card ≤
      4 * 6 ^ k * (Fintype.card V + 1) ^ 2 := by
  let S := rankCandidates r (GlobalPorts.pass fun _ => D) C R
  let P := S.image (ports C)
  have hpool : P ⊆ GlobalPorts.pools (fun _ => D) C := by
    intro p hp
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hp
    have htest := (mem_filter.mp hG).2
    simp only [Bool.and_eq_true, and_assoc] at htest
    exact (GlobalPorts.pass_eq_true (fun _ => D) C _).mp htest.2.1
  unfold rankRetain
  dsimp only
  change (P.biUnion (rankGroup q r C S)).card ≤ _
  calc
    (P.biUnion (rankGroup q r C S)).card ≤
        ∑ p ∈ P, (rankGroup q r C S p).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, 2 ^ (symmDiff p.1 p.2).card := by
      apply sum_le_sum
      intro p hp
      exact (rankGroup_card_le_coordinates q r C S p).trans
        (boundaryCoordinateCount_le_symmDiff r p)
    _ ≤ ∑ p ∈ GlobalPorts.pools (fun _ => D) C,
        2 ^ (symmDiff p.1 p.2).card :=
      sum_le_sum_of_subset hpool
    _ ≤ 4 * 6 ^ k * (Fintype.card V + 1) ^ 2 := weighted_global_pools_le D hk C

/-- Each table of the global rank solver satisfies the weighted `6^k` state bound. -/
theorem weighted_rankRunTable_global_card (D : Finset V) {k : ℕ} (hk : D.card ≤ k)
    (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (rankRunTable q r (GlobalPorts.pass fun _ => D) t).card ≤
      4 * 6 ^ k * (Fintype.card V + 1) ^ 2 := by
  cases t <;> rw [rankRunTable] <;> apply weighted_rankRetain_global_card D hk

/-- The weighted state bound gives the sharper aggregate candidate bound. -/
theorem weighted_rankCandidateCount_global_le (T : BinTree V)
    (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (D : Finset V) {k : ℕ} (hk : D.card ≤ k) (q : V → V → ℚ) (r : V) :
    let N := Fintype.card V
    let M := 4 * 6 ^ k * (N + 1) ^ 2
    rankCandidateCount q r (GlobalPorts.pass fun _ => D) T ≤
      N * (N + 1) ^ 2 + (N - 1) * M ^ 2 := by
  intro N M
  have hM (s : BinTree V) :
      (rankRunTable q r (GlobalPorts.pass fun _ => D) s).card ≤ M :=
    weighted_rankRunTable_global_card D hk q r s
  simpa only [hu, card_univ] using
    rankCandidateCount_le q r (GlobalPorts.pass fun _ => D) M hM T hT

#print axioms dirtyPairWeight_eq
#print axioms weighted_global_pools_le
#print axioms weighted_rankRunTable_global_card
#print axioms weighted_rankCandidateCount_global_le

end TourDecomposition
