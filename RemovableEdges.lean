import CoreRank
import FourComplements

/-!
# Even edges that preserve connectivity

Let a set of vertices induce a graph of minimum degree three or more.
There is a nonempty even set of edges in this graph.
Its removal leaves the full graph connected.
Thus each nonempty vertex set in a minimal first walk has a vertex of internal degree at most two.

## An even subset from the edge count

Remove one vertex from `J`.
Each subset of `F` gives a parity value at each remaining vertex.
If `J.card ≤ F.card`, two different subsets of `F` give the same parity values.
Their symmetric difference is an even subset of `F` that is not empty.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X : Finset E}

private lemma sum_symmDiff_zmod2 (A B : Finset E) (w : E → ZMod 2) :
    (∑ e ∈ symmDiff A B, w e) = (∑ e ∈ A, w e) + ∑ e ∈ B, w e := by
  have hmem (S : Finset E) : ∑ e ∈ S, w e = ∑ e, if e ∈ S then w e else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext e; simp) fun _ _ => rfl
  rw [hmem, hmem, hmem, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;>
    simp [mem_symmDiff, hA, hB, CharTwo.add_self_eq_zero]

omit [Fintype V] in
/-- If the edge count equals or exceeds the vertex count, a nonempty even edge set exists. -/
theorem even_inside_of_card {F : Finset E} {J : Finset V}
    (hj : J.Nonempty) (hi : F ⊆ inside g J) (hN : J.card ≤ F.card) :
    ∃ C : Finset E, C.Nonempty ∧ C ⊆ F ∧ EvenState g C := by
  obtain ⟨v₀, hv₀⟩ := hj
  let J' : Finset V := J.erase v₀
  let δ : V → V → ZMod 2 := fun v u => if u = v then 1 else 0
  let sig : Finset E → (↥J' → ZMod 2) := fun S v =>
    ∑ e ∈ S, (δ v.1 (g e).1 + δ v.1 (g e).2)
  have hlt_card : J'.card < F.card := by
    have he : J'.card + 1 = J.card := card_erase_add_one hv₀
    omega
  have hlt : (univ : Finset (↥J' → ZMod 2)).card < F.powerset.card := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe, card_powerset]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_card
  obtain ⟨A, hA, B, hB, hAB, hsig⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hlt fun _ _ => mem_univ _
  have hAF : A ⊆ F := mem_powerset.mp hA
  have hBF : B ⊆ F := mem_powerset.mp hB
  let C : Finset E := symmDiff A B
  have hCne : C.Nonempty := nonempty_iff_ne_empty.mpr fun h => hAB (symmDiff_eq_empty.mp h)
  have hCF : C ⊆ F := by
    intro e he
    rcases mem_symmDiff.mp he with ⟨h, _⟩ | ⟨h, _⟩
    · exact hAF h
    · exact hBF h
  have hzero : ∀ v ∈ J', (∑ e ∈ C, (δ v (g e).1 + δ v (g e).2)) = 0 := by
    intro v hv
    have heq : sig A ⟨v, hv⟩ = sig B ⟨v, hv⟩ := congrFun hsig ⟨v, hv⟩
    change (∑ e ∈ symmDiff A B, (δ v (g e).1 + δ v (g e).2)) = 0
    rw [sum_symmDiff_zmod2, show (∑ e ∈ A, (δ v (g e).1 + δ v (g e).2)) = sig A ⟨v, hv⟩ from rfl,
      show (∑ e ∈ B, (δ v (g e).1 + δ v (g e).2)) = sig B ⟨v, hv⟩ from rfl, heq,
      CharTwo.add_self_eq_zero]
  refine ⟨C, hCne, hCF, fun f => ?_⟩
  let f' : V → ZMod 2 := fun u => f u + f v₀
  have hf'_eq : ∀ u ∈ J, f' u = ∑ v ∈ J', f' v * δ v u := by
    intro u hu
    by_cases huv : u = v₀
    · subst huv
      have hv0 : ∀ v ∈ J', δ v u = 0 := fun v hv => if_neg fun h => (mem_erase.mp hv).1 h.symm
      rw [sum_eq_zero fun v hv => by rw [hv0 v hv, mul_zero]]
      exact CharTwo.add_self_eq_zero (f u)
    · have hu' : u ∈ J' := mem_erase.mpr ⟨huv, hu⟩
      rw [sum_eq_single u]
      · simp [δ]
      · intro v _ hvu
        simp [δ, Ne.symm hvu]
      · intro hnu
        exact absurd hu' hnu
  have hedge : ∀ e ∈ C,
      f (g e).1 + f (g e).2 = ∑ v ∈ J', f' v * (δ v (g e).1 + δ v (g e).2) := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_inside.mp (hi (hCF he))
    have hshift : f (g e).1 + f (g e).2 = f' (g e).1 + f' (g e).2 := by
      simp only [f']
      calc
        f (g e).1 + f (g e).2 = f (g e).1 + f (g e).2 + (f v₀ + f v₀) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (f (g e).1 + f v₀) + (f (g e).2 + f v₀) := by ring
    rw [hshift, hf'_eq _ h1, hf'_eq _ h2, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  calc
    (∑ e ∈ C, (f (g e).1 + f (g e).2)) =
        ∑ e ∈ C, ∑ v ∈ J', f' v * (δ v (g e).1 + δ v (g e).2) := sum_congr rfl hedge
    _ = ∑ v ∈ J', ∑ e ∈ C, f' v * (δ v (g e).1 + δ v (g e).2) := sum_comm
    _ = ∑ v ∈ J', f' v * ∑ e ∈ C, (δ v (g e).1 + δ v (g e).2) :=
        sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ = ∑ v ∈ J', f' v * 0 := sum_congr rfl fun v hv => by rw [hzero v hv]
    _ = 0 := by simp

#print axioms even_inside_of_card

/-!
## Edge count from vertex degrees

The two ends of each edge in `F` are in `J`.
Each vertex in `J` has a minimum of 2 cut edges in `F`, and one vertex has 3 or more.
The sum of the vertex degrees gives `J.card < F.card`.
-/

omit [Fintype V] in
/-- The number of vertices in `J` is less than the number of edges in `F`. -/
theorem strict_degree_card {F : Finset E} {J : Finset V}
    (hi : F ⊆ inside g J) (hd : ∀ v ∈ J, 2 ≤ (F ∩ border g {v}).card)
    (hs : ∃ v ∈ J, 3 ≤ (F ∩ border g {v}).card) : J.card < F.card := by
  have hsum : (∑ v ∈ J, (F ∩ border g {v}).card) ≤ 2 * F.card := by
    have h := class_edges (g := g) J F (fun e he => mem_inside.mp (hi he)) id
    rw [image_id] at h
    have hcongr : (∑ v ∈ J, (F ∩ border g (J.filter fun u => id u = v)).card) =
        ∑ v ∈ J, (F ∩ border g {v}).card :=
      sum_congr rfl fun v hv => by
        rw [show (J.filter fun u => id u = v) = {v} by
          ext u; simp only [mem_filter, id_eq, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩]
    rw [hcongr] at h
    exact h.le.trans (Nat.mul_le_mul_left 2 (card_filter_le F _))
  obtain ⟨v₀, hv₀, hv₀3⟩ := hs
  have hlt : ∑ _v ∈ J, 2 < ∑ v ∈ J, (F ∩ border g {v}).card :=
    sum_lt_sum (fun v hv => hd v hv) ⟨v₀, hv₀, by omega⟩
  rw [sum_const, smul_eq_mul] at hlt
  omega

#print axioms strict_degree_card

/-!
## Minimum degree of an edge union

The edge set `F` has `EvenState`, is a subset of `X ∩ inside g J`, and contains `X ∩ border g S`.
The edge set `T` is the union of `F` and `X ∩ inside g J ∩ inside g Sᶜ`.
The vertex set `W` contains `J \ S` and each endpoint of each edge in `F`.
Then `T` is a subset of `inside g W`.
Each vertex in `W` has degree 2 or more in `T`, and a vertex in `J \ S` has degree 3 or more.
-/

/-- The minimum degree on `W` is two or more. Some degree is three or more. -/
theorem closed_degree {J S : Finset V} {F : Finset E}
    (he : EvenState g F) (hi : F ⊆ X ∩ inside g J)
    (hloop : ∀ e ∈ X ∩ inside g J, (g e).1 ≠ (g e).2)
    (hd : ∀ v ∈ J, 3 ≤ (X ∩ inside g J ∩ border g {v}).card)
    (hc : X ∩ border g S ⊆ F) (hn : (X ∩ border g S).Nonempty) :
    let T := F ∪ (X ∩ inside g J ∩ inside g Sᶜ)
    ∃ W : Finset V, T ⊆ inside g W ∧
      (∀ v ∈ W, 2 ≤ (T ∩ border g {v}).card) ∧
      (∃ v ∈ W, 3 ≤ (T ∩ border g {v}).card) := by
  intro T
  let K : Finset V := F.image (fun e => (g e).1) ∪ F.image (fun e => (g e).2)
  let W : Finset V := (J \ S) ∪ K
  have hkeep : ∀ v ∈ J \ S, 3 ≤ (T ∩ border g {v}).card := by
    intro v hv
    obtain ⟨hvJ, hvS⟩ := mem_sdiff.mp hv
    have hsub : X ∩ inside g J ∩ border g {v} ⊆ T ∩ border g {v} := by
      intro e he
      rcases mem_inter.mp he with ⟨heXJ, hev⟩
      refine mem_inter.mpr ⟨?_, hev⟩
      by_cases hS : e ∈ border g S
      · exact mem_union_left _ (hc (mem_inter.mpr ⟨(mem_inter.mp heXJ).1, hS⟩))
      · refine mem_union_right _ (mem_inter.mpr ⟨heXJ, mem_inside.mpr ?_⟩)
        have hiff : (g e).1 ∈ S ↔ (g e).2 ∈ S := by
          simpa [mem_border] using hS
        have hv12 : (g e).1 = v ∨ (g e).2 = v := by
          by_contra h
          push_neg at h
          exact (mem_border.mp hev) (by simp [h.1, h.2])
        rcases hv12 with h1 | h2
        · have h1S : (g e).1 ∉ S := h1 ▸ hvS
          exact ⟨mem_compl.mpr h1S, mem_compl.mpr (fun h2S => h1S (hiff.mpr h2S))⟩
        · have h2S : (g e).2 ∉ S := h2 ▸ hvS
          exact ⟨mem_compl.mpr (fun h1S => h2S (hiff.mp h1S)), mem_compl.mpr h2S⟩
    exact le_trans (hd v hvJ) (card_le_card hsub)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with heF | heOut
    · exact mem_inside.mpr
        ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ heF)),
         mem_union_right _ (mem_union_right _ (mem_image_of_mem _ heF))⟩
    · rcases mem_inter.mp heOut with ⟨heXJ, heSc⟩
      obtain ⟨h1J, h2J⟩ := mem_inside.mp (mem_inter.mp heXJ).2
      obtain ⟨h1S, h2S⟩ := mem_inside.mp heSc
      exact mem_inside.mpr
        ⟨mem_union_left _ (mem_sdiff.mpr ⟨h1J, mem_compl.mp h1S⟩),
         mem_union_left _ (mem_sdiff.mpr ⟨h2J, mem_compl.mp h2S⟩)⟩
  · intro v hv
    rcases mem_union.mp hv with hvJS | hvK
    · exact le_trans (by decide) (hkeep v hvJS)
    · have hpos : 0 < (F ∩ border g {v}).card := by
        refine card_pos.mpr ?_
        rcases mem_union.mp hvK with hv1 | hv2
        · rcases mem_image.mp hv1 with ⟨e, heF, rfl⟩
          have hne := hloop e (hi heF)
          exact ⟨e, mem_inter.mpr ⟨heF, mem_border.mpr (by simp [Ne.symm hne])⟩⟩
        · rcases mem_image.mp hv2 with ⟨e, heF, rfl⟩
          have hne := hloop e (hi heF)
          exact ⟨e, mem_inter.mpr ⟨heF, mem_border.mpr (by simp [hne])⟩⟩
      obtain ⟨k, hk⟩ := even_inter_border he {v}
      have h2 : 2 ≤ (F ∩ border g {v}).card := by omega
      exact le_trans h2 (card_le_card (inter_subset_inter subset_union_left Subset.rfl))
  · rcases hn with ⟨e, heXS⟩
    have heF : e ∈ F := hc heXS
    obtain ⟨h1J, h2J⟩ := mem_inside.mp (mem_inter.mp (hi heF)).2
    have hnot : ¬ ((g e).1 ∈ S ↔ (g e).2 ∈ S) := mem_border.mp (mem_inter.mp heXS).2
    by_cases h1S : (g e).1 ∈ S
    · have h2S : (g e).2 ∉ S := fun h2S => hnot (iff_of_true h1S h2S)
      exact ⟨(g e).2, mem_union_left _ (mem_sdiff.mpr ⟨h2J, h2S⟩),
        hkeep (g e).2 (mem_sdiff.mpr ⟨h2J, h2S⟩)⟩
    · exact ⟨(g e).1, mem_union_left _ (mem_sdiff.mpr ⟨h1J, h1S⟩),
        hkeep (g e).1 (mem_sdiff.mpr ⟨h1J, h1S⟩)⟩

#print axioms closed_degree

/-!
## Increase a connected shore

Add the two ends of a border edge to a connected vertex set `S`.
If `C` does not contain that edge or an internal edge of `X \ F` in `S`,
then `X \ C` connects the larger vertex set.
-/

omit [Fintype V] in
/-- Show that a border edge not in `C` gives a larger shore that `X \ C` connects. -/
theorem enlarge_root {S : Finset V} {F C : Finset E} {e : E}
    (hjoin : Joins g (X \ F) S)
    (he : e ∈ X ∩ border g S)
    (hne : e ∉ C)
    (hdis : Disjoint C ((X \ F) ∩ inside g S)) :
    ∃ T : Finset V, S ⊂ T ∧ Joins g (X \ C) T := by
  obtain ⟨heX, heB⟩ := mem_inter.mp he
  have hbord : ¬ ((g e).1 ∈ S ↔ (g e).2 ∈ S) := mem_border.mp heB
  let T : Finset V := insert (g e).1 (insert (g e).2 S)
  have hsub : S ⊆ T := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  refine ⟨T, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => hbord ?_⟩, ?_⟩
  · have h1 : (g e).1 ∈ S := hEq.symm ▸ mem_insert_self _ _
    have h2 : (g e).2 ∈ S := hEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    exact ⟨fun _ => h2, fun _ => h1⟩
  · intro v hv u hu f hf
    have hfe : f (g e).1 = f (g e).2 :=
      hf e (mem_inter.mpr ⟨mem_sdiff.mpr ⟨heX, hne⟩,
        mem_inside.mpr ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩⟩)
    have hfS : ∀ a ∈ (X \ F) ∩ inside g S, f (g a).1 = f (g a).2 := by
      intro a ha
      obtain ⟨haXF, haIn⟩ := mem_inter.mp ha
      obtain ⟨h1, h2⟩ := mem_inside.mp haIn
      exact hf a (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp haXF).1, disjoint_right.mp hdis ha⟩,
        mem_inside.mpr ⟨hsub h1, hsub h2⟩⟩)
    have hconst : ∀ x ∈ T, f x = f (g e).1 := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rfl
      · rcases mem_insert.mp hx with rfl | hxS
        · exact hfe.symm
        · by_cases h1 : (g e).1 ∈ S
          · exact hjoin x hxS (g e).1 h1 f hfS
          · have h2 : (g e).2 ∈ S := by
              by_contra h2
              exact hbord ⟨fun h => absurd h h1, fun h => absurd h h2⟩
            exact (hjoin x hxS (g e).2 h2 f hfS).trans hfe.symm
    exact (hconst v hv).trans (hconst u hu).symm

#print axioms enlarge_root

/-- Removal of some nonempty even subset preserves connectivity. -/
theorem erase_even_inside {J : Finset V} (hx : Connected g X) (hj : J.Nonempty)
    (hloop : ∀ e ∈ X ∩ inside g J, (g e).1 ≠ (g e).2)
    (hd : ∀ v ∈ J, 3 ≤ (X ∩ inside g J ∩ border g {v}).card) :
    ∃ C : Finset E, C.Nonempty ∧ C ⊆ X ∩ inside g J ∧ EvenState g C ∧
      Connected g (X \ C) := by
  classical
  obtain ⟨r, hr⟩ := hj
  let P (S : Finset V) := ∃ C : Finset E, C.Nonempty ∧ C ⊆ X ∩ inside g J ∧
    EvenState g C ∧ Joins g (X \ C) S
  have h0 : P {r} := by
    have hlt := strict_degree_card (g := g) (show X ∩ inside g J ⊆ inside g J from inter_subset_right)
      (fun v hv => le_trans (by decide : 2 ≤ 3) (hd v hv)) ⟨r, hr, hd r hr⟩
    obtain ⟨C, hn, hc, he⟩ := even_inside_of_card (g := g) ⟨r, hr⟩ inter_subset_right hlt.le
    refine ⟨C, hn, hc, he, ?_⟩
    intro v hv u hu f _
    rw [mem_singleton.mp hv, mem_singleton.mp hu]
  obtain ⟨S, hS, hmax⟩ := exists_max_image (univ.filter P) card
    ⟨{r}, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
  obtain ⟨F, hn, hi, he, hjn⟩ := (mem_filter.mp hS).2
  have hne : S.Nonempty := card_pos.mp <| lt_of_lt_of_le (by simp : 0 < ({r} : Finset V).card)
    (hmax _ (mem_filter.mpr ⟨mem_univ _, h0⟩))
  by_cases hall : S = univ
  · subst S
    exact ⟨F, hn, hi, he, fun f hf i j => hjn i (mem_univ _) j (mem_univ _) f
      (fun e h => hf e (mem_inter.mp h).1)⟩
  have hcross : (X ∩ border g S).Nonempty := by
    refine Classical.byContradiction fun hempty => ?_
    have hn' (e) (h : e ∈ X) : (g e).1 ∈ S ↔ (g e).2 ∈ S :=
      Classical.byContradiction fun q => hempty ⟨e, mem_inter.mpr ⟨h, mem_border.mpr q⟩⟩
    obtain ⟨v, hv⟩ := hne
    apply hall
    apply eq_univ_of_forall
    intro u
    have h := hx (fun i => decide (i ∈ S)) (by simpa using hn') v u
    simpa [hv] using h
  have keep {C : Finset E} (hnC : C.Nonempty) (hiC : C ⊆ X ∩ inside g J)
      (heC : EvenState g C) (hdC : Disjoint C ((X \ F) ∩ inside g S)) :
      X ∩ border g S ⊆ C := by
    intro e he'
    refine Classical.byContradiction fun hne' => ?_
    obtain ⟨T, ht, hjt⟩ := enlarge_root hjn he' hne' hdC
    exact not_le_of_gt (card_lt_card ht) (hmax T (mem_filter.mpr
      ⟨mem_univ _, C, hnC, hiC, heC, hjt⟩))
  have hsub := keep hn hi he (disjoint_sdiff_self_right.mono_right inter_subset_left)
  let B := F ∪ (X ∩ inside g J ∩ inside g Sᶜ)
  obtain ⟨W, hw, hwd, hws⟩ := closed_degree he hi hloop hd hsub hcross
  have hlt : W.card < B.card := strict_degree_card hw hwd hws
  obtain ⟨e, he'⟩ := hcross
  have hle : W.card ≤ (B.erase e).card := by
    rw [card_erase_of_mem (mem_union_left _ (hsub he') : e ∈ B)]
    exact Nat.le_sub_one_of_lt hlt
  obtain ⟨v, hv, _⟩ := hws
  obtain ⟨C, hc, hC, hev⟩ := even_inside_of_card (g := g) ⟨v, hv⟩
    ((erase_subset e B).trans hw) hle
  have hB := hC.trans (erase_subset e B)
  have hcJ := hB.trans (union_subset hi inter_subset_left)
  have hdj : Disjoint C ((X \ F) ∩ inside g S) := by
    refine disjoint_left.mpr fun f hf hf' => ?_
    rcases mem_union.mp (hB hf) with h | h
    · exact (mem_sdiff.mp (mem_inter.mp hf').1).2 h
    · exact (mem_compl.mp (mem_inside.mp (mem_inter.mp h).2).1)
        (mem_inside.mp (mem_inter.mp hf').2).1
  exact False.elim ((mem_erase.mp (hC (keep hc hcJ hev hdj he'))).1 rfl)

#print axioms erase_even_inside

/-- Each nonempty vertex set in a minimal first walk has minimum internal degree at most two. -/
theorem sparse_first_walk (hc : Connected g X) (he : EvenState g X)
    (hl : ∀ e ∈ X, (g e).1 ≠ (g e).2)
    (hm : ∀ Y : Finset E, Y ⊆ X → Connected g Y → EvenState g Y → X.card ≤ Y.card)
    (U : Finset V) (hu : U.Nonempty) :
    ∃ v ∈ U, (X ∩ inside g U ∩ border g {v}).card ≤ 2 := by
  by_contra! hd
  obtain ⟨C, hn, hs, hv, hj⟩ := erase_even_inside hc hu
    (fun e h => hl e (mem_inter.mp h).1) hd
  have hcx := hs.trans inter_subset_left
  have hz : EvenState g (X \ C) := by
    intro f
    have h := sum_sdiff (f := fun e => f (g e).1 + f (g e).2) hcx
    rwa [he f, hv f, add_zero] at h
  have ht : X \ C ⊂ X := by
    obtain ⟨e, h⟩ := hn
    exact ⟨sdiff_subset, fun hh => (mem_sdiff.mp (hh (hcx h))).2 h⟩
  exact not_le_of_gt (card_lt_card ht) (hm _ ht.1 hj hz)

#print axioms sparse_first_walk


end
end RailBridge.Uniform
