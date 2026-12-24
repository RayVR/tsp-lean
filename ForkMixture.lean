import ForkPrices

/-!
# Distribution of row repairs across three arms

The theorem `distribute_arms` selects one repair set for each row of a finite row set.
Each arm gets at most `q` repairs. The root gets no repair. The paid arms can be different
in each row.
-/

namespace RailBridge.Paired
open Finset

/-- A finite set `F` with `F.card + a + b + c ≤ 3 * q` has two subsets `F₁` and `F₂` such
that `F₁`, `F₂` and the remainder keep the loads `a`, `b` and `c` at or below `q`. -/
private theorem split_free {Ω : Type} [DecidableEq Ω] (F : Finset Ω) (q a b c : ℕ)
    (ha : a ≤ q) (hb : b ≤ q) (hc : c ≤ q) (hF : F.card + a + b + c ≤ 3 * q) :
    ∃ F₁ F₂ : Finset Ω, F₁ ⊆ F ∧ F₂ ⊆ F ∧ a + F₁.card ≤ q ∧ b + F₂.card ≤ q ∧
      c + ((F \ F₁) \ F₂).card ≤ q := by
  obtain ⟨F₁, hF₁, hc₁⟩ := exists_subset_card_eq (min_le_left F.card (q - a))
  obtain ⟨F₂, hF₂, hc₂⟩ := exists_subset_card_eq (min_le_left (F \ F₁).card (q - b))
  have hs₁ := Finset.card_sdiff_add_card_eq_card hF₁
  have hs₂ := Finset.card_sdiff_add_card_eq_card hF₂
  refine ⟨F₁, F₂, hF₁, fun x hx => (Finset.mem_sdiff.mp (hF₂ hx)).1, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Each row gets a repair set that satisfies its condition `C`. No repair set contains
arm `0`, and each arm is in at most `q` repair sets. A row in `P` uses its paid set.
A row in `M` that is not in `P` uses one free arm. Each other row uses no arm. -/
private theorem distribute_arms {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P M : Finset Ω) (q : ℕ) (hp : P.card ≤ q) (hm : P.card + M.card ≤ 3*q)
    (C : Ω → Finset (Fin 4) → Prop)
    (paid : ∀ i ∈ P, ∃ R : Finset (Fin 4), 0 ∉ R ∧
      R.card ≤ (if i ∈ M then 2 else 1) ∧ C i R)
    (free : ∀ i ∉ P, i ∈ M → ∀ j : Fin 4, j ≠ 0 → C i {j})
    (unused : ∀ i ∉ P, i ∉ M → C i ∅) :
    ∃ R : Ω → Finset (Fin 4), (∀ i, C i (R i)) ∧
      (∀ i, 0 ∉ R i) ∧ ∀ j, (univ.filter fun i => j ∈ R i).card ≤ q := by
  choose! g hg using paid
  have hloc : ∀ s : Finset (Fin 4), (if 1 ∈ s then 1 else 0) + (if 2 ∈ s then 1 else 0) +
      (if 3 ∈ s then 1 else 0) ≤ s.card := by decide
  have hA : ∀ j : Fin 4, ∃ A : Finset Ω, (∀ i, i ∈ A ↔ i ∈ P ∧ j ∈ g i) ∧
      A.card = ∑ i ∈ P, (if j ∈ g i then 1 else 0) := fun j =>
    ⟨P.filter (fun i => j ∈ g i), fun _ => Finset.mem_filter, Finset.card_filter _ _⟩
  obtain ⟨Q, hQ, kQ⟩ : ∃ Q : Finset Ω, (∀ i, i ∈ Q ↔ i ∈ P ∧ i ∈ M) ∧
      Q.card = ∑ i ∈ P, (if i ∈ M then 1 else 0) :=
    ⟨P.filter (fun i => i ∈ M), fun _ => Finset.mem_filter, Finset.card_filter _ _⟩
  obtain ⟨A₁, hA₁, k₁⟩ := hA 1
  obtain ⟨A₂, hA₂, k₂⟩ := hA 2
  obtain ⟨A₃, hA₃, k₃⟩ := hA 3
  have hsum : A₁.card + A₂.card + A₃.card ≤ P.card + Q.card := by
    rw [k₁, k₂, k₃, kQ, Finset.card_eq_sum_ones P, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := (hg i hi).2.1
    have h' := hloc (g i)
    by_cases hM : i ∈ M
    · rw [if_pos hM] at h ⊢
      omega
    · rw [if_neg hM] at h ⊢
      omega
  have hq₁ := Finset.card_le_card (fun i hi => ((hA₁ i).mp hi).1 : A₁ ⊆ P)
  have hq₂ := Finset.card_le_card (fun i hi => ((hA₂ i).mp hi).1 : A₂ ⊆ P)
  have hq₃ := Finset.card_le_card (fun i hi => ((hA₃ i).mp hi).1 : A₃ ⊆ P)
  have hsQ := Finset.card_sdiff_add_card_eq_card (fun i hi => ((hQ i).mp hi).2 : Q ⊆ M)
  obtain ⟨F₁, F₂, hF₁, hF₂, hc₁, hc₂, hc₃⟩ :=
    split_free (M \ Q) q A₁.card A₂.card A₃.card (by omega) (by omega) (by omega)
      (by omega)
  have key : ∀ i, ∃ S : Finset (Fin 4), C i S ∧ 0 ∉ S ∧ (1 ∈ S → i ∈ A₁ ∨ i ∈ F₁) ∧
      (2 ∈ S → i ∈ A₂ ∨ i ∈ F₂) ∧ (3 ∈ S → i ∈ A₃ ∨ i ∈ ((M \ Q) \ F₁) \ F₂) := by
    intro i
    by_cases hiP : i ∈ P
    · exact ⟨g i, (hg i hiP).2.2, (hg i hiP).1, fun h => Or.inl ((hA₁ i).mpr ⟨hiP, h⟩),
        fun h => Or.inl ((hA₂ i).mpr ⟨hiP, h⟩), fun h => Or.inl ((hA₃ i).mpr ⟨hiP, h⟩)⟩
    · by_cases hi₁ : i ∈ F₁
      · exact ⟨{1}, free i hiP (Finset.mem_sdiff.mp (hF₁ hi₁)).1 1 (by decide), by decide,
          fun _ => Or.inr hi₁, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · by_cases hi₂ : i ∈ F₂
        · exact ⟨{2}, free i hiP (Finset.mem_sdiff.mp (hF₂ hi₂)).1 2 (by decide), by decide,
            fun h => absurd h (by decide), fun _ => Or.inr hi₂,
            fun h => absurd h (by decide)⟩
        · by_cases hiM : i ∈ M
          · have hiQ : i ∉ Q := fun h => hiP ((hQ i).mp h).1
            exact ⟨{3}, free i hiP hiM 3 (by decide), by decide,
              fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun _ => Or.inr (Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hiM, hiQ⟩, hi₁⟩, hi₂⟩)⟩
          · exact ⟨∅, unused i hiP hiM, by decide, fun h => absurd h (by decide),
              fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  choose R hR using key
  have hj4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  refine ⟨R, fun i => (hR i).1, fun i => (hR i).2.1, fun j => ?_⟩
  rcases hj4 j with rfl | rfl | rfl | rfl
  · refine Nat.le_trans (Finset.card_le_card ?_)
      (Nat.le_trans (Finset.card_union_le A₁ F₁) hc₁)
    intro i hi
    exact absurd (Finset.mem_filter.mp hi).2 (hR i).2.1
  · refine Nat.le_trans (Finset.card_le_card ?_)
      (Nat.le_trans (Finset.card_union_le A₁ F₁) hc₁)
    intro i hi
    exact Finset.mem_union.mpr ((hR i).2.2.1 (Finset.mem_filter.mp hi).2)
  · refine Nat.le_trans (Finset.card_le_card ?_)
      (Nat.le_trans (Finset.card_union_le A₂ F₂) hc₂)
    intro i hi
    exact Finset.mem_union.mpr ((hR i).2.2.2.1 (Finset.mem_filter.mp hi).2)
  · refine Nat.le_trans (Finset.card_le_card ?_)
      (Nat.le_trans (Finset.card_union_le A₃ (((M \ Q) \ F₁) \ F₂)) hc₃)
    intro i hi
    exact Finset.mem_union.mpr ((hR i).2.2.2.2 (Finset.mem_filter.mp hi).2)

end RailBridge.Paired

/-!
# Transfer of a list of rows with a different split in each row

Each row has its own graph, its own order of the four arms at `v`, and its own coloring and
repair set of the smaller graph. The edges at `v` have fixed labels `p`. The permutation `σ i`
gives the order of the arms on row `i`, and it keeps the label `0` at the root arm.

The lift keeps the two colors of each row connected after the removal of the root of that row.
Each edge is a repair on at most `q` rows, and the edge `p 0` is not a repair on a row. Each
kept edge of a row is a repair on that row if and only if it was a repair before.

The arm sets use the fixed labels. Thus the count of rows for each arm does not depend on the
order of the arms in a row.
-/

namespace RailBridge.Paired
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A change of the arm order moves the arm set through the permutation. -/
private theorem reopen_image {g : E → V × V} {v : V} (p : Fin 4 → E)
    (σ : Equiv.Perm (Fin 4)) (H : Finset (Smaller g v)) (T : Finset (Fin 4)) :
    reopen p H (T.image σ) = reopen (p ∘ σ) H T := by
  unfold reopen
  rw [image_image]

/-- A labeled arm is in the lifted repair set if and only if its label is in the arm set. -/
private theorem arm_mem_reopen {g : E → V × V} {v : V} {p : Fin 4 → E}
    {σ : Equiv.Perm (Fin 4)} {a : Fin 4 → Rest v} (h : Arms g v (p ∘ σ) a)
    (H : Finset (Smaller g v)) (R : Finset (Fin 4)) (j : Fin 4) :
    p j ∈ reopen p H R ↔ j ∈ R := by
  constructor
  · intro he
    unfold reopen at he
    rcases mem_union.mp he with he|he
    · obtain ⟨k,hk,hkj⟩ := mem_image.mp he
      have hs : (p ∘ σ) (σ.symm k) = (p ∘ σ) (σ.symm j) := by
        simp only [Function.comp_apply,Equiv.apply_symm_apply]
        exact hkj
      have hi : σ.symm k = σ.symm j := h.distinct hs
      rw [← σ.symm.injective hi]
      exact hk
    · obtain ⟨d,_,hd⟩ := mem_image.mp he
      have hd' : d.val = (p ∘ σ) (σ.symm j) := by
        simp only [Function.comp_apply,Equiv.apply_symm_apply]
        exact hd
      have hm := congrArg (collapse g v (p ∘ σ)) hd'
      simp only [collapse_keep,h.at_arm,reduceCtorEq] at hm
  · exact fun hj => mem_union_left _ (mem_image_of_mem _ hj)

/-- A kept edge is in the lifted repair set if and only if it is in the smaller repair set. -/
private theorem keep_mem_reopen {g : E → V × V} {v : V} {p : Fin 4 → E}
    {σ : Equiv.Perm (Fin 4)} {a : Fin 4 → Rest v} (h : Arms g v (p ∘ σ) a)
    (H : Finset (Smaller g v)) (R : Finset (Fin 4)) (d : Keep g v) :
    d.val ∈ reopen p H R ↔ Sum.inr d ∈ H := by
  constructor
  · intro he
    unfold reopen at he
    rcases mem_union.mp he with he|he
    · obtain ⟨k,_,hk⟩ := mem_image.mp he
      have hk' : (p ∘ σ) (σ.symm k) = d.val := by
        simp only [Function.comp_apply,Equiv.apply_symm_apply]
        exact hk
      have hm := congrArg (collapse g v (p ∘ σ)) hk'
      simp only [collapse_keep,h.at_arm,reduceCtorEq] at hm
    · obtain ⟨c,hc,hcd⟩ := mem_image.mp he
      have hm : Sum.inr c ∈ H := (mem_filter.mp hc).2
      rwa [Subtype.ext hcd] at hm
  · exact fun hd => mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ d,hd⟩))

private theorem zero_not_pair (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    ∀ k ∈ ({1, j} : Finset (Fin 4)), k ≠ 0 := by
  intro k hk hk0
  subst hk0
  rcases mem_insert.mp hk with h1|h1
  · exact absurd h1 (by decide)
  · rcases hj with rfl|rfl <;> exact absurd (mem_singleton.mp h1) (by decide)

private theorem zero_not_single (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    ∀ k ∈ ({j} : Finset (Fin 4)), k ≠ 0 := by
  intro k hk hk0
  subst hk0
  rcases hj with rfl|rfl <;> exact absurd (mem_singleton.mp hk) (by decide)

/-- Lift the rows with a common repair limit `q` per edge.
Count the rows with a repair on the new interior edge and the rows with equal colors.
A row in both sets counts twice. The sum must be at most `3 * q`.
Each kept edge retains its repairs. The root arm needs no repair. -/
theorem Arms.repair_pool {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (g : Ω → E → V × V) (v : V) (p : Fin 4 → E) (σ : Ω → Equiv.Perm (Fin 4))
    (hz : ∀ i, σ i 0 = 0) (a : Ω → Fin 4 → Rest v)
    (h : ∀ i, Arms (g i) v (p ∘ σ i) (a i))
    (hl : ∀ (i : Ω) (e : E), (g i e).1 ≠ (g i e).2)
    (x : ∀ i, Smaller (g i) v → Bool) (H : ∀ i, Finset (Smaller (g i) v)) (q : ℕ)
    (hc : ∀ (i : Ω) (b : Bool),
      Away (smooth (g i) (a i)) (a i 0) (color (x i) b ∪ H i))
    (hp : (univ.filter fun i : Ω => Sum.inl true ∈ H i).card ≤ q)
    (hm : (univ.filter fun i : Ω => Sum.inl true ∈ H i).card +
      (univ.filter fun i : Ω => x i (Sum.inl false) = x i (Sum.inl true)).card ≤ 3 * q)
    (hq : ∀ e : E, (univ.filter fun i : Ω => e ∈ reopen (p ∘ σ i) (H i) ∅).card ≤ q) :
    ∃ H' : Ω → Finset E,
      (∀ (i : Ω) (b : Bool), Away (g i) (a i 0).val
        (color (x i ∘ collapse (g i) v (p ∘ σ i)) b ∪ H' i)) ∧
      (∀ e : E, (univ.filter fun i : Ω => e ∈ H' i).card ≤ q) ∧
      (∀ i : Ω, p 0 ∉ H' i) ∧
      ∀ (i : Ω) (d : Keep (g i) v), d.val ∈ H' i ↔ Sum.inr d ∈ H i := by
  -- A set of arm indices without the index `0` gives a set of labels without the label `0`.
  have hzero : ∀ (i : Ω) (T : Finset (Fin 4)), (∀ k ∈ T, k ≠ 0) →
      (0 : Fin 4) ∉ T.image (σ i) := by
    intro i T hT h0
    obtain ⟨k,hk,hk0⟩ := mem_image.mp h0
    exact hT k hk ((σ i).injective (hk0.trans (hz i).symm))
  -- Select the arm labels of each row. No label is selected on more than `q` rows.
  obtain ⟨R,hR,h0,hcap⟩ : ∃ R : Ω → Finset (Fin 4),
      (∀ (i : Ω) (b : Bool), Away (g i) (a i 0).val
        (color (x i ∘ collapse (g i) v (p ∘ σ i)) b ∪ reopen p (H i) (R i))) ∧
      (∀ i : Ω, (0 : Fin 4) ∉ R i) ∧
      ∀ j : Fin 4, (univ.filter fun i : Ω => j ∈ R i).card ≤ q := by
    refine distribute_arms (univ.filter fun i : Ω => Sum.inl true ∈ H i)
      (univ.filter fun i : Ω => x i (Sum.inl false) = x i (Sum.inl true)) q hp hm
      (fun i S => ∀ b : Bool, Away (g i) (a i 0).val
        (color (x i ∘ collapse (g i) v (p ∘ σ i)) b ∪ reopen p (H i) S))
      ?_ ?_ ?_
    · -- The interior edge is a repair on the row.
      intro i _
      by_cases hM : i ∈ univ.filter fun k : Ω => x k (Sum.inl false) = x k (Sum.inl true)
      · obtain ⟨j,hj,hA⟩ := (h i).extra_repair (hl i) (hc i)
        refine ⟨({1, j} : Finset (Fin 4)).image (σ i),
          hzero i _ (zero_not_pair j hj),?_,?_⟩
        · rw [if_pos hM]
          exact le_trans card_image_le card_le_two
        · intro b
          rw [reopen_image]
          exact hA b
      · obtain ⟨j,hj,hA⟩ := (h i).one_repair (hc i)
          (fun hs => hM (mem_filter.mpr ⟨mem_univ i,hs⟩))
        refine ⟨({j} : Finset (Fin 4)).image (σ i),
          hzero i _ (zero_not_single j hj),?_,?_⟩
        · rw [if_neg hM]
          exact le_trans card_image_le (card_singleton j).le
        · intro b
          rw [reopen_image]
          exact hA b
    · -- The interior edge is not a repair and the colors agree: each arm is sufficient.
      intro i hi _ j hj b
      have hk : (σ i).symm j ≠ 0 := fun hk =>
        hj (((σ i).apply_symm_apply j).symm.trans ((congrArg (⇑(σ i)) hk).trans (hz i)))
      have he : reopen p (H i) {j} = reopen (p ∘ σ i) (H i) {(σ i).symm j} := by
        rw [← reopen_image p (σ i) (H i) {(σ i).symm j},image_singleton,
          Equiv.apply_symm_apply]
      rw [he]
      exact (h i).reconnect (x := x i) (H := H i) (R := {(σ i).symm j})
        (fun ht => (hi (mem_filter.mpr ⟨mem_univ i,ht⟩)).elim)
        (fun _ => ⟨(σ i).symm j,hk,Or.inr (mem_singleton_self _)⟩) (hc i) b
    · -- The interior edge is not a repair and the colors are different: no arm is necessary.
      intro i hi hM b
      have hs : x i (Sum.inl false) ≠ x i (Sum.inl true) :=
        fun hs' => hM (mem_filter.mpr ⟨mem_univ i,hs'⟩)
      have B : ∀ s t c : Bool, s ≠ t → s ≠ c → t = c := by decide
      have e1 : decide ((1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3) = false := by decide
      have e2 : decide ((2 : Fin 4) = 2 ∨ (2 : Fin 4) = 3) = true := by decide
      have ht : ∀ c : Bool, ∃ k : Fin 4, k ≠ 0 ∧
          (x i (Sum.inl (decide (k = 2 ∨ k = 3))) = c ∨ k ∈ (∅ : Finset (Fin 4))) := by
        intro c
        by_cases hb : x i (Sum.inl false) = c
        · exact ⟨1,by decide,
            Or.inl ((congrArg (fun t : Bool => x i (Sum.inl t)) e1).trans hb)⟩
        · exact ⟨2,by decide,
            Or.inl ((congrArg (fun t : Bool => x i (Sum.inl t)) e2).trans (B _ _ _ hs hb))⟩
      have he : reopen p (H i) ∅ = reopen (p ∘ σ i) (H i) ∅ := by
        rw [← reopen_image p (σ i) (H i) ∅,image_empty]
      rw [he]
      exact (h i).reconnect (x := x i) (H := H i) (R := ∅)
        (fun ht' => (hi (mem_filter.mpr ⟨mem_univ i,ht'⟩)).elim) ht (hc i) b
  -- A labeled arm has the rows of its label. Each other edge is a kept edge on each row.
  have hrows : ∀ e : E, (univ.filter fun i : Ω => e ∈ reopen p (H i) (R i)).card ≤ q := by
    intro e
    by_cases he : ∃ j, p j = e
    · obtain ⟨j,rfl⟩ := he
      refine le_trans (card_le_card ?_) (hcap j)
      intro i hi
      exact mem_filter.mpr
        ⟨mem_univ i,(arm_mem_reopen (h i) (H i) (R i) j).mp (mem_filter.mp hi).2⟩
    · refine le_trans (card_le_card ?_) (hq e)
      intro i hi
      rcases (h i).cases (hl i) e with ⟨d,hd⟩|⟨k,hk⟩
      · have hm' : d.val ∈ reopen p (H i) (R i) := by
          rw [hd]
          exact (mem_filter.mp hi).2
        have hin : d.val ∈ reopen (p ∘ σ i) (H i) ∅ :=
          mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
            ⟨mem_univ d,(keep_mem_reopen (h i) (H i) (R i) d).mp hm'⟩))
        rw [hd] at hin
        exact mem_filter.mpr ⟨mem_univ i,hin⟩
      · exact (he ⟨σ i k,hk⟩).elim
  exact ⟨fun i => reopen p (H i) (R i),hR,hrows,
    fun i hi => h0 i ((arm_mem_reopen (h i) (H i) (R i) 0).mp hi),
    fun i d => keep_mem_reopen (h i) (H i) (R i) d⟩

#print axioms Arms.repair_pool

end RailBridge.Paired

/-!
# The paid law at an inserted vertex

A list of `6 * q` rows of smaller graphs gives a paid law of the initial graph. Each row has
its own order of the four arms at the inserted vertex `v`. The rows have equal weights.

The repair sets come from `Arms.repair_pool`. Each edge is a repair on at most `q` rows, thus
the repair price is at most one sixth of the total price for each nonnegative price.

At `v` the two comparisons follow from the arm order and the count of rows with equal colors.
The edge `A v` is the root arm. The edge `B v` is an arm of the interior edge on each row.
The colors of these two edges are different on the `4 * q` rows where the two smaller edges
at `v` have different colors.
-/

namespace RailBridge.Paired
open Finset

/-- With equal weights, the separation is the weight times the sum of the differences. -/
private theorem sep_uniform {Ω E : Type} [Fintype Ω] [Fintype E] (c : ℝ)
    (x : Ω → E → Bool) (e f : E) :
    sep (fun _ => c) x e f = c * ∑ i, diff (x i e) (x i f) := by
  rw [mul_sum]
  rfl

private theorem row_diff_side (y : Bool → Bool) (b : Bool) :
    diff (y false) (y b) ≤ diff (y false) (y true) := by
  cases b <;> simp [diff]
  split <;> norm_num

/-- The rows with different values and the rows with equal values are all the rows. -/
private theorem row_diff_count {Ω : Type} [Fintype Ω] (s t : Ω → Bool) :
    ∑ i, diff (s i) (t i) + ((univ.filter fun i : Ω => s i = t i).card : ℝ) =
      (Fintype.card Ω : ℝ) := by
  have ht : ((univ.filter fun i : Ω => s i = t i).card : ℝ) =
      ∑ i, (if s i = t i then (1 : ℝ) else 0) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [ht, ← sum_add_distrib]
  calc
    _ = ∑ _i : Ω, (1 : ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      unfold diff
      split <;> simp
    _ = _ := by simp

private theorem share_exact (c q D : ℝ) (h1 : 6 * q * c = 1) (hD : D + 2 * q = 6 * q) :
    c * D = 2 / 3 := by
  nlinarith only [h1, congrArg (fun x : ℝ => c * x) hD]

private theorem pay_bound (c q S W : ℝ) (hc : 0 ≤ c) (h1 : 6 * q * c = 1)
    (hS : S ≤ q * W) : 6 * (c * S) ≤ W := by
  have h2 : c * S ≤ c * (q * W) := mul_le_mul_of_nonneg_left hS hc
  calc 6 * (c * S) ≤ 6 * (c * (q * W)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 6 * q * c * W := by ring
    _ = W := by rw [h1,one_mul]

/-- If each edge is a repair on at most `q` rows, the sum of the repair prices of all rows is
at most `q` times the total price. -/
private theorem pool_cost {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]
    (H : Ω → Finset E) (w : E → ℝ) (q : ℕ) (hw : ∀ d, 0 ≤ w d)
    (hcap : ∀ d : E, (univ.filter fun i : Ω => d ∈ H i).card ≤ q) :
    ∑ i : Ω, ∑ d ∈ H i, w d ≤ (q : ℝ) * ∑ d : E, w d := by
  have h1 : ∀ i : Ω, ∑ d ∈ H i, w d = ∑ d : E, (if d ∈ H i then w d else 0) := by
    intro i
    rw [← sum_filter]
    simp
  calc ∑ i : Ω, ∑ d ∈ H i, w d
      = ∑ i : Ω, ∑ d : E, (if d ∈ H i then w d else 0) := sum_congr rfl fun i _ => h1 i
    _ = ∑ d : E, ∑ i : Ω, (if d ∈ H i then w d else 0) := sum_comm
    _ = ∑ d : E, ((univ.filter fun i : Ω => d ∈ H i).card : ℝ) * w d := by
        refine sum_congr rfl fun d _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ ∑ d : E, (q : ℝ) * w d := sum_le_sum fun d _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcap d)) (hw d)
    _ = (q : ℝ) * ∑ d : E, w d := (mul_sum _ _ _).symm

/-- An edge of the lifted repair set without arms is a kept edge of the smaller repair set. -/
private theorem mem_reopen_empty {W E : Type} [DecidableEq W] [Fintype E] [DecidableEq E]
    {g : E → W × W} {v : W} {p : Fin 4 → E} {H : Finset (Smaller g v)} {d : E}
    (hd : d ∈ reopen p H ∅) : ∃ c : Keep g v, Sum.inr c ∈ H ∧ c.val = d := by
  unfold reopen at hd
  rw [image_empty,empty_union] at hd
  obtain ⟨c,hc,hcd⟩ := mem_image.mp hd
  exact ⟨c,(mem_filter.mp hc).2,hcd⟩

/-- The smaller edge of a labeled arm depends on the position of the label in the arm order. -/
private theorem collapse_label {W E : Type} [DecidableEq W] [Fintype E] [DecidableEq E]
    {g : E → W × W} {v : W} {p : Fin 4 → E} {σ : Equiv.Perm (Fin 4)} {a : Fin 4 → Rest v}
    (h : Arms g v (p ∘ σ) a) (m : Fin 4) :
    collapse g v (p ∘ σ) (p m) = .inl (decide (σ.symm m = 2 ∨ σ.symm m = 3)) := by
  have hm : p m = (p ∘ σ) (σ.symm m) := by
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
  exact (congrArg (collapse g v (p ∘ σ)) hm).trans (h.at_arm (σ.symm m))

/-- The root arm has the color of the smaller edge at the root. -/
private theorem label_root {W E : Type} [DecidableEq W] [Fintype E] [DecidableEq E]
    {g : E → W × W} {v : W} {p : Fin 4 → E} {σ : Equiv.Perm (Fin 4)} {a : Fin 4 → Rest v}
    (h : Arms g v (p ∘ σ) a) (hz : σ 0 = 0) (y : Smaller g v → Bool) :
    y (collapse g v (p ∘ σ) (p 0)) = y (.inl false) := by
  have h0 : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hz.symm
  have e0 : decide ((0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3) = false := by decide
  rw [collapse_label h,h0,e0]

/-- A label that is not at the positions `0` and `1` has the color of the interior edge. -/
private theorem label_far {W E : Type} [DecidableEq W] [Fintype E] [DecidableEq E]
    {g : E → W × W} {v : W} {p : Fin 4 → E} {σ : Equiv.Perm (Fin 4)} {a : Fin 4 → Rest v}
    (h : Arms g v (p ∘ σ) a) (hz : σ 0 = 0) {j : Fin 4} (hj : j ≠ 0) (h1 : σ 1 ≠ j)
    (y : Smaller g v → Bool) :
    y (collapse g v (p ∘ σ) (p j)) = y (.inl true) := by
  have h23 : ∀ n : Fin 4, n ≠ 0 → n ≠ 1 → (n = 2 ∨ n = 3) := by decide
  have hs : σ.symm j = 2 ∨ σ.symm j = 3 :=
    h23 (σ.symm j) (fun hn => hj ((σ.symm_apply_eq.mp hn).trans hz))
      (fun hn => h1 (σ.symm_apply_eq.mp hn).symm)
  rw [collapse_label h,decide_eq_true hs]

/-- The root arm and a labeled arm have different colors only if the two smaller edges at
the split vertex have different colors. -/
private theorem label_side {W E : Type} [DecidableEq W] [Fintype E] [DecidableEq E]
    {g : E → W × W} {v : W} {p : Fin 4 → E} {σ : Equiv.Perm (Fin 4)} {a : Fin 4 → Rest v}
    (h : Arms g v (p ∘ σ) a) (hz : σ 0 = 0) (y : Smaller g v → Bool) (k : Fin 4) :
    diff (y (collapse g v (p ∘ σ) (p 0))) (y (collapse g v (p ∘ σ) (p k))) ≤
      diff (y (.inl false)) (y (.inl true)) := by
  rw [label_root h hz y,collapse_label h k]
  exact row_diff_side (fun b => y (.inl b)) (decide (σ.symm k = 2 ∨ σ.symm k = 3))

private theorem sep_far {W E Ω : Type} [DecidableEq W] [Fintype E] [DecidableEq E]
    [Fintype Ω] {g : E → W × W} {v : W} {p : Fin 4 → E} {σ : Ω → Equiv.Perm (Fin 4)}
    {a : Ω → Fin 4 → Rest v} (h : ∀ i, Arms g v (p ∘ σ i) (a i)) (hz : ∀ i, σ i 0 = 0)
    (y : Ω → Smaller g v → Bool) (c : ℝ) {j : Fin 4} (hj : j ≠ 0)
    (h1 : ∀ i, σ i 1 ≠ j) :
    sep (fun _ : Ω => c) (fun i => y i ∘ collapse g v (p ∘ σ i)) (p 0) (p j) =
      c * ∑ i, diff (y i (.inl false)) (y i (.inl true)) := by
  rw [sep_uniform]
  exact congrArg (fun r => c * r) (sum_congr rfl fun i _ =>
    congrArg₂ diff (label_root (h i) (hz i) (y i)) (label_far (h i) (hz i) hj (h1 i) (y i)))

private theorem sep_side {W E Ω : Type} [DecidableEq W] [Fintype E] [DecidableEq E]
    [Fintype Ω] {g : E → W × W} {v : W} {p : Fin 4 → E} {σ : Ω → Equiv.Perm (Fin 4)}
    {a : Ω → Fin 4 → Rest v} (h : ∀ i, Arms g v (p ∘ σ i) (a i)) (hz : ∀ i, σ i 0 = 0)
    (y : Ω → Smaller g v → Bool) (c : ℝ) (hc : 0 ≤ c) (k : Fin 4) :
    sep (fun _ : Ω => c) (fun i => y i ∘ collapse g v (p ∘ σ i)) (p 0) (p k) ≤
      c * ∑ i, diff (y i (.inl false)) (y i (.inl true)) := by
  rw [sep_uniform]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => label_side (h i) (hz i) (y i) k) hc

/-- A list of `6 * q` rows of smaller graphs at the inserted vertex `v` gives a paid law.

Row `i` has the arm order `p ∘ σ i` at `v` and the root `none`. Its coloring `y i` of the
smaller graph has even degrees, and its repair set `K i` keeps the two colors connected after
the removal of the root. Each smaller edge is a repair on at most `q` rows. The two smaller
edges at `v` have equal colors on `2 * q` rows.

The lifted coloring of row `i` is `y i ∘ collapse g (some v) (p ∘ σ i)`, and each row has the
weight `1 / (Fintype.card Ω)`. The two comparisons are hypotheses at each vertex other than
`v`. At `v` they follow: `A v` is the root arm `p 0`, `B v` is an arm `p j` that is not at
the positions `0` and `1` of a row, and `C v` is an arm `p k`. The cut states at the root
ports `e` have the distribution `u`.

Then `PaidLaw g A B C e w u` is true for each nonnegative price `w`. -/
theorem Arms.paid_response {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype Ω] [DecidableEq Ω]
    (g : E → Option V × Option V) (v : V) (p : Fin 4 → E)
    (σ : Ω → Equiv.Perm (Fin 4)) (hz : ∀ i, σ i 0 = 0)
    (a : Ω → Fin 4 → Rest (some v))
    (h : ∀ i, Arms g (some v) (p ∘ σ i) (a i))
    (ha : ∀ i, (a i 0).val = none)
    (hl : ∀ d, (g d).1 ≠ (g d).2)
    (q : ℕ) (hq : 0 < q) (hΩ : Fintype.card Ω = 6 * q)
    (y : Ω → Smaller g (some v) → Bool) (K : Ω → Finset (Smaller g (some v)))
    (hy : ∀ i, Parity (smooth g (a i)) (y i))
    (hc : ∀ (i : Ω) (b : Bool), Away (smooth g (a i)) (a i 0) (color (y i) b ∪ K i))
    (hK : ∀ d : Smaller g (some v), (univ.filter fun i : Ω => d ∈ K i).card ≤ q)
    (hM : (univ.filter fun i : Ω => y i (Sum.inl false) = y i (Sum.inl true)).card = 2 * q)
    (A B C : V → E) (e : Fin 4 → E) (u : Fin 4 → ℝ)
    {j k : Fin 4} (hj : j ≠ 0) (h1 : ∀ i, σ i 1 ≠ j)
    (hAv : A v = p 0) (hBv : B v = p j) (hCv : C v = p k)
    (hAB : ∀ t : V, t ≠ v → 2 / 3 ≤ sep (fun _ : Ω => 1 / (Fintype.card Ω : ℝ))
      (fun i => y i ∘ collapse g (some v) (p ∘ σ i)) (A t) (B t))
    (hAC : ∀ t : V, t ≠ v → sep (fun _ : Ω => 1 / (Fintype.card Ω : ℝ))
      (fun i => y i ∘ collapse g (some v) (p ∘ σ i)) (A t) (C t) ≤ 2 / 3)
    (hu : ∀ m : Fin 4,
      (∑ i : Ω, if cutState ((y i ∘ collapse g (some v) (p ∘ σ i)) ∘ e) = m
        then 1 / (Fintype.card Ω : ℝ) else 0) = u m)
    (w : E → ℝ) (hw : ∀ d, 0 ≤ w d) :
    PaidLaw g A B C e w u := by
  -- The common weight of a row.
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hN : (Fintype.card Ω : ℝ) = 6 * q := by exact_mod_cast hΩ
  have h6 : (0 : ℝ) < 6 * q := by linarith
  have hNpos : (0 : ℝ) < Fintype.card Ω := by linarith
  have hc0 : (0 : ℝ) ≤ 1 / (Fintype.card Ω : ℝ) := div_nonneg zero_le_one hNpos.le
  have hcN : (Fintype.card Ω : ℝ) * (1 / (Fintype.card Ω : ℝ)) = 1 := by
    rw [one_div]
    exact mul_inv_cancel₀ hNpos.ne'
  have hc1 : 6 * (q : ℝ) * (1 / (Fintype.card Ω : ℝ)) = 1 := by
    rw [← hN]
    exact hcN
  have hone : ∑ _i : Ω, 1 / (Fintype.card Ω : ℝ) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact hcN
  -- The hypotheses of the transfer of the repair sets.
  have hm' : (univ.filter fun i : Ω => Sum.inl true ∈ K i).card +
      (univ.filter fun i : Ω => y i (Sum.inl false) = y i (Sum.inl true)).card ≤ 3 * q := by
    have := hK (Sum.inl true)
    omega
  have hkeep : ∀ d : E,
      (univ.filter fun i : Ω => d ∈ reopen (p ∘ σ i) (K i) ∅).card ≤ q := by
    intro d
    by_cases hd : ∃ c : Keep g (some v), c.val = d
    · obtain ⟨c,rfl⟩ := hd
      refine le_trans (card_le_card ?_) (hK (Sum.inr c))
      intro i hi
      obtain ⟨c',hc',hcc⟩ := mem_reopen_empty (mem_filter.mp hi).2
      rw [Subtype.ext hcc] at hc'
      exact mem_filter.mpr ⟨mem_univ i,hc'⟩
    · refine le_trans (card_le_card ?_) (hK (Sum.inl true))
      intro i hi
      obtain ⟨c',_,hcc⟩ := mem_reopen_empty (mem_filter.mp hi).2
      exact (hd ⟨c',hcc⟩).elim
  obtain ⟨H',hA,hcap,_,_⟩ := Arms.repair_pool (fun _ : Ω => g) (some v) p σ hz a h
    (fun _ => hl) y K q hc (hK (Sum.inl true)) hm' hkeep
  have hA' : ∀ (i : Ω) (b : Bool),
      Away g none (color (y i ∘ collapse g (some v) (p ∘ σ i)) b ∪ H' i) := by
    intro i b
    have ht := hA i b
    rw [ha i] at ht
    exact ht
  -- The repair price.
  have hpay : 6 * (∑ i : Ω, 1 / (Fintype.card Ω : ℝ) * ∑ d ∈ H' i, w d) ≤ ∑ d : E, w d := by
    rw [← mul_sum]
    exact pay_bound _ _ _ _ hc0 hc1 (pool_cost H' w q hw hcap)
  -- The two comparisons at the inserted vertex.
  have hM' : ((univ.filter fun i : Ω => y i (Sum.inl false) = y i (Sum.inl true)).card : ℝ) =
      2 * q := by exact_mod_cast hM
  have hD : ∑ i : Ω, diff (y i (Sum.inl false)) (y i (Sum.inl true)) +
      ((univ.filter fun i : Ω => y i (Sum.inl false) = y i (Sum.inl true)).card : ℝ) =
      (Fintype.card Ω : ℝ) :=
    row_diff_count (fun i => y i (Sum.inl false)) (fun i => y i (Sum.inl true))
  rw [hM',hN] at hD
  have hshare : 1 / (Fintype.card Ω : ℝ) *
      ∑ i : Ω, diff (y i (Sum.inl false)) (y i (Sum.inl true)) = 2 / 3 :=
    share_exact _ _ _ hc1 hD
  have hABv : sep (fun _ : Ω => 1 / (Fintype.card Ω : ℝ))
      (fun i => y i ∘ collapse g (some v) (p ∘ σ i)) (p 0) (p j) = 2 / 3 :=
    (sep_far h hz y (1 / (Fintype.card Ω : ℝ)) hj h1).trans hshare
  have hACv : sep (fun _ : Ω => 1 / (Fintype.card Ω : ℝ))
      (fun i => y i ∘ collapse g (some v) (p ∘ σ i)) (p 0) (p k) ≤ 2 / 3 :=
    le_trans (sep_side h hz y (1 / (Fintype.card Ω : ℝ)) hc0 k) (le_of_eq hshare)
  refine ⟨Ω,‹Fintype Ω›,fun _ => 1 / (Fintype.card Ω : ℝ),
    fun i => y i ∘ collapse g (some v) (p ∘ σ i),H',fun _ => hc0,hone,
    fun i => (h i).parity hl (hy i),fun i r b => Away.interior (hA' i b) r,hpay,?_,?_,hu⟩
  · intro t
    by_cases ht : t = v
    · rw [ht,hAv,hBv]
      exact le_of_eq hABv.symm
    · exact hAB t ht
  · intro t
    by_cases ht : t = v
    · rw [ht,hAv,hCv]
      exact hACv
    · exact hAC t ht

#print axioms Arms.paid_response

end RailBridge.Paired

/-!
# Share of the separated rows with an equal partner

Each row has a score, which is the sum of its six separation marks. The score plus
`diff r s` is at most 4, plus two times `diff r s` in a row with an equal partner.
If the mean score is at least 4, the rows with an equal partner carry at least half of
the mean of `diff r s`.
-/

namespace RailBridge.Paired
open Finset

variable {Ω : Type} [Fintype Ω]

/-- The sum of the six separation marks of one row. The flag `β` selects the two local
marks. -/
noncomputable def forkScore (β r s c d t x y : Bool) : ℝ :=
  (if β then diff r s + diff x y else diff y r + diff x s) + diff x r + diff y s +
    diff t c + diff t d

/-- With the two even constraints, the score and `diff r s` add to at most 4, plus two
times `diff r s` with an equal partner. -/
theorem forkScore_add (β r s c d t x y : Bool)
    (hr : Even (r.toNat + s.toNat + c.toNat + d.toNat))
    (hv : Even (c.toNat + x.toNat + y.toNat + t.toNat)) :
    forkScore β r s c d t x y + diff r s ≤ 4 + 2 * (if β then diff r s else 0) := by
  cases β
  · show diff y r + diff x s + diff x r + diff y s + diff t c + diff t d + diff r s ≤
      4 + 2 * 0
    linarith [two_star_point r s c d x y t hr hv]
  · cases r <;> cases s <;> cases c <;> cases d <;> cases t <;> cases x <;> cases y <;>
      first | exact absurd hr (by decide) | norm_num [forkScore, diff]

/-- The weighted score and the weighted `diff r s` add to at most four times the total
weight plus two times the weighted `diff r s` of the rows with an equal partner. -/
theorem fork_share_weight (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (β r s c d t x y : Ω → Bool)
    (hr : ∀ i, Even ((r i).toNat + (s i).toNat + (c i).toNat + (d i).toNat))
    (hv : ∀ i, Even ((c i).toNat + (x i).toNat + (y i).toNat + (t i).toNat)) :
    ∑ i, w i * forkScore (β i) (r i) (s i) (c i) (d i) (t i) (x i) (y i) +
      ∑ i, w i * diff (r i) (s i) ≤
      4 * ∑ i, w i + 2 * ∑ i, (if β i then w i else 0) * diff (r i) (s i) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := forkScore_add (β i) (r i) (s i) (c i) (d i) (t i) (x i) (y i) (hr i) (hv i)
  split_ifs at h ⊢ <;> linarith [mul_le_mul_of_nonneg_left h (hw i)]

/-- If the mean score is at least 4, the mean of `diff r s` is at most two times its part
on the rows with an equal partner. -/
theorem fork_share_le (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (β r s c d t x y : Ω → Bool)
    (hr : ∀ i, Even ((r i).toNat + (s i).toNat + (c i).toNat + (d i).toNat))
    (hv : ∀ i, Even ((c i).toNat + (x i).toNat + (y i).toNat + (t i).toNat))
    (hM : 4 ≤ ∑ i, p i * forkScore (β i) (r i) (s i) (c i) (d i) (t i) (x i) (y i)) :
    ∑ i, p i * diff (r i) (s i) ≤
      2 * ∑ i, (if β i then p i else 0) * diff (r i) (s i) := by
  linarith [fork_share_weight p hp β r s c d t x y hr hv]

/-- The unequal choices have a mean score of at least four.
The equal choices separate the two root edges two thirds of the time.
Only those choices can contribute to the separation rate. -/
theorem fork_share_eq (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (β r s c d t x y : Ω → Bool)
    (hr : ∀ i, Even ((r i).toNat + (s i).toNat + (c i).toNat + (d i).toNat))
    (hv : ∀ i, Even ((c i).toNat + (x i).toNat + (y i).toNat + (t i).toNat))
    (hM : 4 * ∑ i, (if β i then 0 else p i) ≤ ∑ i, (if β i then 0 else p i) *
      forkScore (β i) (r i) (s i) (c i) (d i) (t i) (x i) (y i))
    (hT : ∑ i, (if β i then p i else 0) * diff (r i) (s i) =
      2 / 3 * ∑ i, (if β i then p i else 0)) :
    ∑ i, p i * diff (r i) (s i) = 2 / 3 * ∑ i, (if β i then p i else 0) := by
  have hw : ∀ i, 0 ≤ (if β i then 0 else p i) := fun i => by split_ifs; exacts [le_rfl, hp i]
  have h := fork_share_weight (fun i => if β i then 0 else p i) hw β r s c d t x y hr hv
  have hz : ∑ i, (if β i then (if β i then 0 else p i) else 0) * diff (r i) (s i) = 0 :=
    Finset.sum_eq_zero fun i _ => by split_ifs <;> exact zero_mul _
  have hsplit : ∑ i, p i * diff (r i) (s i) = ∑ i, (if β i then p i else 0) *
      diff (r i) (s i) + ∑ i, (if β i then 0 else p i) * diff (r i) (s i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hnn : 0 ≤ ∑ i, (if β i then 0 else p i) * diff (r i) (s i) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (by unfold diff; split_ifs <;> norm_num)
  linarith

end RailBridge.Paired

#print axioms RailBridge.Paired.fork_share_le
#print axioms RailBridge.Paired.fork_share_eq

/-! # Separation and repair rates for a cut with two interior edges -/

namespace RailBridge.Paired
open Finset

/-- Let `c` be a cut with two vertices `a`, `b` other than `u` on different sides. Each edge
that crosses `c` away from `u` is `e` or `f`. The four colors at `r`, `s`, `e`, `f` have an even
sum on each row. Then the rows with equal colors at `r` and `s` have a repair at `e` or `f`. -/
theorem two_root_edges {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Ω] (g : E → V × V) (u a b : V) (c : V → Bool) (r s e f : E)
    (ha : a ≠ u) (hb : b ≠ u) (hab : c a ≠ c b)
    (hcut : ∀ d, (g d).1 ≠ u → (g d).2 ≠ u → c (g d).1 ≠ c (g d).2 → d = e ∨ d = f)
    (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (x : Ω → E → Bool) (H : Ω → Finset E)
    (hx : ∀ i, Even ((x i r).toNat + (x i s).toNat + (x i e).toNat + (x i f).toNat))
    (hA : ∀ i b, Away g u (color (x i) b ∪ H i)) :
    1 ≤ sep p x r s + ∑ i, p i * (if e ∈ H i then (1 : ℝ) else 0) +
      ∑ i, p i * (if f ∈ H i then (1 : ℝ) else 0) := by
  have key : ∀ i, (1 : ℝ) ≤ diff (x i r) (x i s) + (if e ∈ H i then (1 : ℝ) else 0) +
      (if f ∈ H i then (1 : ℝ) else 0) := by
    intro i
    unfold diff
    by_cases hrs : x i r = x i s
    · have B : ∀ k l m n : Bool, Even (k.toNat + l.toNat + m.toNat + n.toNat) → k = l →
          m = n := by decide
      have B2 : ∀ k : Bool, k ≠ !k := by decide
      have hef : x i e = x i f := B _ _ _ _ (hx i) hrs
      have hH : e ∈ H i ∨ f ∈ H i := by
        by_contra hn
        refine hab (hA i (!(x i e)) c ?_ a b ha hb)
        intro d hd h1 h2
        by_contra hcd
        rcases hcut d h1 h2 hcd with h|h
        · rw [h] at hd
          rcases mem_union.mp hd with hd|hd
          · exact B2 _ (mem_filter.mp hd).2
          · exact (not_or.mp hn).1 hd
        · rw [h] at hd
          rcases mem_union.mp hd with hd|hd
          · exact B2 _ (hef.trans (mem_filter.mp hd).2)
          · exact (not_or.mp hn).2 hd
      rcases hH with h|h
      · rw [if_pos hrs,if_pos h]
        split_ifs <;> norm_num
      · rw [if_pos hrs,if_pos h]
        split_ifs <;> norm_num
    · rw [if_neg hrs]
      split_ifs <;> norm_num
  calc (1 : ℝ) = ∑ i, p i * 1 := by simp only [mul_one,hp1]
    _ ≤ ∑ i, p i * (diff (x i r) (x i s) + (if e ∈ H i then (1 : ℝ) else 0) +
        (if f ∈ H i then (1 : ℝ) else 0)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i) (hp i)
    _ = sep p x r s + ∑ i, p i * (if e ∈ H i then (1 : ℝ) else 0) +
        ∑ i, p i * (if f ∈ H i then (1 : ℝ) else 0) := by
      simp only [mul_add,sum_add_distrib]
      rfl

#print axioms two_root_edges

end RailBridge.Paired
