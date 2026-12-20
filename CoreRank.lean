import SpareCover
import PartitionCharge

/-!
# Edge count for label classes

A function gives a label to each vertex in a set.
The proof counts each edge with different end labels two times.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
/-- Count each edge with different end labels two times. -/
theorem class_edges (K : Finset V) (F : Finset E) {J : Type} [DecidableEq J]
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K) (t : V → J) :
    (∑ z ∈ K.image t, (F ∩ border g (K.filter fun v => t v = z)).card) =
      2 * (F.filter fun e => t (g e).1 ≠ t (g e).2).card := by
  simp_rw [← filter_mem_eq_inter, card_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter]
  obtain ⟨h1, h2⟩ := hs e he
  by_cases huv : t (g e).1 = t (g e).2
  · simp [h1, h2, huv]
  · have hpair :
        ((K.image t).filter fun z => e ∈ border g (K.filter fun v => t v = z)) =
          {t (g e).1, t (g e).2} := by
      ext z
      simp only [mem_filter, mem_border, h1, h2, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, hz⟩
        by_cases h1z : t (g e).1 = z
        · exact Or.inl h1z.symm
        · by_cases h2z : t (g e).2 = z
          · exact Or.inr h2z.symm
          · exact absurd (iff_of_false h1z h2z) hz
      · rintro (rfl | rfl)
        · exact ⟨mem_image_of_mem t h1, by simp [Ne.symm huv]⟩
        · exact ⟨mem_image_of_mem t h2, by simp [huv]⟩
    rw [hpair, card_pair huv, if_pos huv, mul_one]

#print axioms class_edges


/-!
# Count the classes with a common label

If a class in `K.image t` has the same value of `f i` as a different class, its fiber contains two or more elements.
The sum on the fibers of `fun z => z i` gives a limit on the number of these classes.
-/

omit [Fintype V] in
/-- Give a limit on classes in `K.image t` that have the same `f i` value as a different class. -/
theorem class_loss (K : Finset V) (f : Fin 3 → V → V) (i : Fin 3) :
    let t := fun x j => f j x
    (∑ z ∈ K.image t,
      if ∃ x ∈ K.filter (fun v => t v = z), ∃ y ∈ K,
          y ∉ K.filter (fun v => t v = z) ∧ f i x = f i y then 1 else 0) +
       2 * (K.image (f i)).card ≤ 2 * (K.image t).card := by
  intro t
  let A : Finset (Fin 3 → V) := K.image t
  let B : Finset V := K.image (f i)
  let p : (Fin 3 → V) → V := fun z => z i
  let w : (Fin 3 → V) → ℕ := fun z =>
    if ∃ x ∈ K.filter (fun v => t v = z), ∃ y ∈ K,
        y ∉ K.filter (fun v => t v = z) ∧ f i x = f i y then 1 else 0
  have hmaps : ∀ z ∈ A, p z ∈ B := fun z hz => by
    rcases mem_image.mp hz with ⟨x, hx, rfl⟩
    exact mem_image_of_mem (f i) hx
  have hfiber : ∀ b ∈ B,
      (∑ z ∈ A.filter (fun z => p z = b), w z) + 2 ≤
      2 * (A.filter (fun z => p z = b)).card := by
    intro b hb
    rcases mem_image.mp hb with ⟨u, hu, rfl⟩
    set F := A.filter (fun z => p z = f i u)
    have hpos : 0 < F.card :=
      card_pos.mpr ⟨t u, mem_filter.mpr ⟨mem_image_of_mem t hu, rfl⟩⟩
    by_cases h2 : 2 ≤ F.card
    · have hle : (∑ z ∈ F, w z) ≤ ∑ _z ∈ F, 1 :=
        sum_le_sum fun _ _ => by dsimp only [w]; split_ifs <;> omega
      simp only [sum_const, smul_eq_mul, mul_one] at hle
      omega
    · have hzero : (∑ z ∈ F, w z) = 0 := by
        apply sum_eq_zero
        intro z hz
        dsimp only [w]
        rw [if_neg]
        rintro ⟨x, hx, y, hy, hny, hxy⟩
        have htx : t x = z := (mem_filter.mp hx).2
        have hty_ne : t y ≠ z := fun h => hny (mem_filter.mpr ⟨hy, h⟩)
        have hty_mem : t y ∈ F := by
          refine mem_filter.mpr ⟨mem_image_of_mem t hy, ?_⟩
          exact hxy.symm.trans ((congrArg p htx).trans (mem_filter.mp hz).2)
        have hlt : 1 < F.card := one_lt_card.mpr ⟨z, hz, t y, hty_mem, hty_ne.symm⟩
        omega
      omega
  have hsum := sum_le_sum hfiber
  rw [sum_add_distrib, sum_fiberwise_of_maps_to hmaps, sum_const, smul_eq_mul, mul_comm,
    ← mul_sum, ← card_eq_sum_card_fiberwise hmaps] at hsum
  exact hsum

#print axioms class_loss


/-!
# Values of a map on a vertex subset

The union of `S` and `F` connects all vertices.
Each edge in `F` has its two endpoints in a vertex subset `K` that is not empty.
If a map `f` is constant on each edge in `S`, its image on all vertices is equal to its image on `K`.
-/

omit [Fintype E] in
/-- Show that the image of `f` on all vertices is equal to the image of `f` on `K`. -/
theorem forced_range (K : Finset V) (hne : K.Nonempty) (F S : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (hc : Connected g (S ∪ F))
    (f : V → V) (hf : ∀ e ∈ S, f (g e).1 = f (g e).2) :
    univ.image f = K.image f := by
  refine Subset.antisymm (fun z hz => ?_) (image_subset_image (subset_univ K))
  by_contra hzk
  have hne_z : ∀ w ∈ K, f w ≠ z := fun w hw h => hzk (h ▸ mem_image_of_mem f hw)
  have hconst := hc (fun w => decide (f w = z)) fun e he => by
    rcases mem_union.mp he with hS | hF
    · simp [hf e hS]
    · simp [hne_z _ (hs e hF).1, hne_z _ (hs e hF).2]
  obtain ⟨v, -, hv⟩ := mem_image.mp hz
  obtain ⟨k, hk⟩ := hne
  have hvk := hconst v k
  simp [hv, hne_z k hk] at hvk

#print axioms forced_range


/-!
# Sum the cut bounds on the label classes

Each vertex map has the same image on all vertices and on `K`.
The sum of the cut limits on the label classes gives a limit on the image sizes.
-/

/-- Give a limit on the sum of the label image sizes from `P ∩ F`. -/
theorem core_labels (K : Finset V) (hne : K.Nonempty)
    (F : Finset E) (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (d : Fin 3 → E → V × V) (S : Fin 3 → Finset E)
    (hc : ∀ i, Connected (d i) (S i ∪ F)) (hd : ∀ i, ∀ e ∈ F, d i e = g e)
    (a : V → ℕ) (ha : ∑ v ∈ K, a v ≤ 6)
    (hcut : ∀ f : Fin 3 → V → V,
      (∀ i, ∀ e ∈ S i, f i (d i e).1 = f i (d i e).2) →
      ∀ U : Finset V, U.Nonempty → U ⊂ K →
        6 ≤ (F ∩ border g U).card + (∑ v ∈ U, a v) +
          (∑ i : Fin 3, if ∃ x ∈ U, ∃ y ∈ K, y ∉ U ∧ f i x = f i y then 1 else 0))
    (P : Finset E) (f : Fin 3 → V → V)
    (hf : ∀ i e, e ∈ S i ∨ e ∉ P → f i (d i e).1 = f i (d i e).2) :
    (∑ i, ((univ.image (f i)).card - 1)) ≤ (P ∩ F).card := by
  have hfS : ∀ i, ∀ e ∈ S i, f i (d i e).1 = f i (d i e).2 :=
    fun i e he => hf i e (Or.inl he)
  have himg : ∀ i, univ.image (f i) = K.image (f i) := fun i =>
    forced_range (g := d i) K hne F (S i) (fun e he => hd i e he ▸ hs e he)
      (hc i) (f i) (hfS i)
  simp_rw [himg]
  let t : V → Fin 3 → V := fun v j => f j v
  let Z : Finset (Fin 3 → V) := K.image t
  by_cases hZ : Z.card ≤ 1
  · have hzero : ∀ i : Fin 3, (K.image (f i)).card - 1 = 0 := fun i => by
      have hsub : K.image (f i) = Z.image (fun z => z i) := by
        ext y; simp [Z, t]
      have hle : (K.image (f i)).card ≤ 1 := hsub ▸ card_image_le.trans hZ
      omega
    simp [hzero]
  · have hZgt : 1 < Z.card := by omega
    have hsum : ∑ _z ∈ Z, 6 ≤ ∑ z ∈ Z,
        ((F ∩ border g (K.filter fun v => t v = z)).card +
          (∑ v ∈ K.filter (fun v => t v = z), a v) +
          (∑ i : Fin 3, if ∃ x ∈ K.filter (fun v => t v = z), ∃ y ∈ K,
            y ∉ K.filter (fun v => t v = z) ∧ f i x = f i y then 1 else 0)) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      obtain ⟨z', hz', hne'⟩ := exists_ne_of_one_lt_card hZgt (t u)
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz'
      have hneU : (K.filter fun v => t v = t u).Nonempty :=
        ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
      have hssU : K.filter (fun v => t v = t u) ⊂ K :=
        Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ K, fun heq => by
          have hwU : w ∈ K.filter (fun v => t v = t u) := heq.symm ▸ hw
          exact hne' (mem_filter.mp hwU).2⟩
      exact hcut f hfS _ hneU hssU
    rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib, sum_add_distrib,
      class_edges K F hs t,
      sum_fiberwise_of_maps_to (g := t) (fun v hv => mem_image_of_mem t hv),
      sum_comm] at hsum
    have hcross : (F.filter fun e => t (g e).1 ≠ t (g e).2).card ≤ (P ∩ F).card := by
      refine card_le_card fun e he => ?_
      obtain ⟨heF, hnet⟩ := mem_filter.mp he
      refine mem_inter.mpr ⟨Classical.byContradiction fun heP => hnet ?_, heF⟩
      funext i
      simpa [t, hd i e heF] using hf i e (Or.inr heP)
    have hloss (i : Fin 3) :
        (∑ z ∈ Z, if ∃ x ∈ K.filter (fun v => t v = z), ∃ y ∈ K,
          y ∉ K.filter (fun v => t v = z) ∧ f i x = f i y then 1 else 0) +
        2 * (K.image (f i)).card ≤ 2 * Z.card := class_loss K f i
    have hpos : ∀ i, 0 < (K.image (f i)).card := fun i => (hne.image (f i)).card_pos
    have h0 := hloss 0
    have h1 := hloss 1
    have h2 := hloss 2
    have hp0 := hpos 0
    have hp1 := hpos 1
    have hp2 := hpos 2
    simp only [Fin.sum_univ_three] at hsum ⊢
    omega

#print axioms core_labels


/-!
# Three connections on a set of free edges

Prescribed edges have zero capacity for the other connections.
The three graphs agree on the free edges.
-/

theorem core_pack (K : Finset V) (hne : K.Nonempty)
    (F : Finset E) (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (d : Fin 3 → E → V × V) (S : Fin 3 → Finset E)
    (hc : ∀ i, Connected (d i) (S i ∪ F)) (hd : ∀ i, ∀ e ∈ F, d i e = g e)
    (a : V → ℕ) (ha : ∑ v ∈ K, a v ≤ 6)
    (hcut : ∀ f : Fin 3 → V → V,
      (∀ i, ∀ e ∈ S i, f i (d i e).1 = f i (d i e).2) →
      ∀ U : Finset V, U.Nonempty → U ⊂ K →
        6 ≤ (F ∩ border g U).card + (∑ v ∈ U, a v) +
          (∑ i : Fin 3, if ∃ x ∈ U, ∃ y ∈ K, y ∉ U ∧ f i x = f i y then 1 else 0)) :
    ∃ W : Fin 3 → Finset E, (∀ i, W i ⊆ F) ∧ (∀ i, Connected (d i) (S i ∪ W i)) ∧
      (∀ e, (∑ i, if e ∈ W i then 1 else 0 : ℕ) ≤ 1) := by
  haveI : Nonempty V := ⟨hne.choose⟩
  let b (e : E) := if e ∈ F then 1 else 0
  have hall (i) : Connected (d i) univ := connected_mono (hc i) (subset_univ _)
  have hr (P : Finset E) : (∑ i, repairRank (d i) (S i) P) ≤ ∑ e ∈ P, b e := by
    choose f hf he using fun i => repair_rank_labels (hall i) (S i) P
    simp_rw [← he]
    rw [show (∑ e ∈ P, b e) = (P ∩ F).card from by rw [← filter_mem_eq_inter, card_filter]]
    exact core_labels K hne F hs d S hc hd a ha hcut P f hf
  obtain ⟨W, hW, hb⟩ := repair_pack hall hr
  refine ⟨W, ?_, hW, fun e => (hb e).trans ?_⟩
  · intro i e hi
    have hle : (if e ∈ W i then 1 else 0 : ℕ) ≤ b e :=
      (single_le_sum (s := univ) (f := fun j => if e ∈ W j then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hb e)
    by_contra hn
    simp [b, hn, hi] at hle
  · unfold b
    split <;> decide

#print axioms core_pack


end
end RailBridge.Uniform
