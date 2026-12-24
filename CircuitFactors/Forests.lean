import MarkedAtoms
import RepairPack
import FreeSpan
import ComponentBorders
import TerminalSearch.Expansion

/-!
# A spanning tree and a tree without one vertex

Inside a six-edge shore, a set of size at least two has at most twice its size minus three edges.
Apply this inequality to components with and without the selected vertex.
The two repair ranks then fit the capacity of one copy of each internal edge.
-/

namespace RailBridge.Paired

open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private theorem eq_of_paths_flat {W : Type} [DecidableEq W]
    {X : Finset E} {U : Finset V} {a b : V} {f : V → W}
    (hr : (paths g X U).r a b)
    (hf : ∀ e ∈ X ∩ inside g U, f (g e).1 = f (g e).2) : f a = f b := by
  by_contra hne
  have h := hr (fun z => decide (f z = f a)) (by
    intro e he
    exact congrArg (fun w => decide (w = f a)) (hf e he))
  simp [hne, Ne.symm hne] at h

omit [Fintype V] in
private theorem card_eq_sum_ite (S : Finset E) :
    S.card = ∑ e : E, if e ∈ S then 1 else 0 := by
  rw [← card_filter, filter_mem_eq_inter, univ_inter]

omit [Fintype V] in
private theorem inside_card_of_six
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A : Finset V} (hd : (border g A).card = 6) :
    (inside g A).card = 2 * A.card - 3 := by
  have hs := paid_counts hg hl A
  rw [hd] at hs
  omega

private theorem inside_le_of_six
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) {A S : Finset V} (hSA : S ⊆ A)
    (hac : 2 ≤ Aᶜ.card) (hs : 2 ≤ S.card) :
    (inside g S).card + 3 ≤ 2 * S.card := by
  have hcomp : 2 ≤ Sᶜ.card := by
    apply hac.trans
    apply card_le_card
    intro x hx
    exact mem_compl.mpr fun hsx => mem_compl.mp hx (hSA hsx)
  have hb : 6 ≤ (border g S).card := by
    rw [card_border_eq_boundary]
    exact h6 S hs hcomp
  have hc := paid_counts hg hl S
  omega

omit [Fintype V] in
private theorem sum_inside_insert_part
    (hl : ∀ e, (g e).1 ≠ (g e).2) {U : Finset V} {v : V}
    (hv : v ∉ U) (P : Finpartition U) {R : Finset E}
    (hR : R ⊆ inside g (insert v U))
    (hflat : ∀ e ∈ R, (g e).1 ∈ U → (g e).2 ∈ U →
      P.part (g e).1 = P.part (g e).2) :
    ∑ C ∈ P.parts, (R ∩ inside g (insert v C)).card = R.card := by
  simp_rw [card_eq_sum_ite]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases heR : e ∈ R
  · have heA := mem_inside.mp (hR heR)
    rcases mem_insert.mp heA.1 with h1 | h1 <;>
      rcases mem_insert.mp heA.2 with h2 | h2
    · exact (hl e (h1.trans h2.symm)).elim
    ·
      have h2p : P.part (g e).2 ∈ P.parts := P.part_mem.mpr h2
      have hterm (C : Finset V) (_hC : C ∈ P.parts) :
          e ∈ R ∩ inside g (insert v C) ↔ (g e).2 ∈ C := by
        constructor
        · intro he
          rcases mem_insert.mp (mem_inside.mp (mem_inter.mp he).2).2 with h | h
          · exact (hl e (h1.trans h.symm)).elim
          · exact h
        · intro h
          exact mem_inter.mpr ⟨heR,
            mem_inside.mpr ⟨mem_insert.mpr (.inl h1), mem_insert_of_mem h⟩⟩
      rw [sum_eq_single (P.part (g e).2)]
      · simp [hterm _ h2p, P.mem_part_self.mpr h2, heR]
      · intro C hC hne
        simp only [hterm C hC]
        rw [if_neg (fun h2C => hne (P.part_eq_of_mem hC h2C).symm)]
      · exact fun h => (h h2p).elim
    ·
      have h1p : P.part (g e).1 ∈ P.parts := P.part_mem.mpr h1
      have hterm (C : Finset V) (_hC : C ∈ P.parts) :
          e ∈ R ∩ inside g (insert v C) ↔ (g e).1 ∈ C := by
        constructor
        · intro he
          rcases mem_insert.mp (mem_inside.mp (mem_inter.mp he).2).1 with h | h
          · exact (hl e (h.trans h2.symm)).elim
          · exact h
        · intro h
          exact mem_inter.mpr ⟨heR,
            mem_inside.mpr ⟨mem_insert_of_mem h, mem_insert.mpr (.inl h2)⟩⟩
      rw [sum_eq_single (P.part (g e).1)]
      · simp [hterm _ h1p, P.mem_part_self.mpr h1, heR]
      · intro C hC hne
        simp only [hterm C hC]
        rw [if_neg (fun h1C => hne (P.part_eq_of_mem hC h1C).symm)]
      · exact fun h => (h h1p).elim
    · have hp : P.part (g e).1 = P.part (g e).2 := hflat e heR h1 h2
      have hmem : P.part (g e).1 ∈ P.parts := P.part_mem.mpr h1
      have hterm (C : Finset V) (hC : C ∈ P.parts) :
          e ∈ R ∩ inside g (insert v C) ↔ (g e).1 ∈ C := by
        constructor
        · intro he
          rcases mem_insert.mp (mem_inside.mp (mem_inter.mp he).2).1 with h | h
          · exact (hv (h.symm ▸ h1)).elim
          · exact h
        · intro h
          have hpart : C = P.part (g e).1 := (P.part_eq_of_mem hC h).symm
          have h2C : (g e).2 ∈ C := by
            rw [hpart, hp]
            exact P.mem_part_self.mpr h2
          exact mem_inter.mpr ⟨heR,
            mem_inside.mpr ⟨mem_insert_of_mem h, mem_insert_of_mem h2C⟩⟩
      rw [sum_eq_single (P.part (g e).1)]
      · simp [hterm _ hmem, P.mem_part_self.mpr h1, heR]
      · intro C hC hne
        simp only [hterm C hC]
        rw [if_neg (fun h1C => hne (P.part_eq_of_mem hC h1C).symm)]
      · exact fun h => (h hmem).elim
  · simp [heR]

omit [Fintype V] in
private theorem component_edge_bound
    (hl : ∀ e, (g e).1 ≠ (g e).2) {U : Finset V} {v : V}
    (hv : v ∉ U) (P : Finpartition U) {R : Finset E}
    (hR : R ⊆ inside g (insert v U))
    (hflat : ∀ e ∈ R, (g e).1 ∈ U → (g e).2 ∈ U →
      P.part (g e).1 = P.part (g e).2)
    (hsparse : ∀ S : Finset V, S ⊆ insert v U → 2 ≤ S.card →
      (inside g S).card + 3 ≤ 2 * S.card) :
    R.card + 2 * P.parts.card ≤ 2 * U.card +
      (P.parts.filter fun C =>
        ((R ∩ inside g (insert v C)) \ inside g C).Nonempty).card := by
  let J := P.parts.filter fun C =>
    ((R ∩ inside g (insert v C)) \ inside g C).Nonempty
  have hpart (C : Finset V) (hC : C ∈ P.parts) :
      (R ∩ inside g (insert v C)).card + 2 ≤
        2 * C.card + if C ∈ J then 1 else 0 := by
    have hCU : C ⊆ U := P.le hC
    have hvC : v ∉ C := fun h => hv (hCU h)
    have hcard : (insert v C).card = C.card + 1 := by
      rw [card_insert_of_not_mem hvC]
    have htwo : 2 ≤ (insert v C).card := by
      have hpos := (P.nonempty_of_mem_parts hC).card_pos
      rw [hcard]
      omega
    have hsub : insert v C ⊆ insert v U := insert_subset_insert v hCU
    have hs := hsparse (insert v C) hsub htwo
    have hle : (R ∩ inside g (insert v C)).card ≤
        (inside g (insert v C)).card := card_le_card inter_subset_right
    by_cases hCJ : C ∈ J
    · rw [if_pos hCJ]
      omega
    · rw [if_neg hCJ]
      have hempty : (R ∩ inside g (insert v C)) \ inside g C = ∅ := by
        rw [eq_empty_iff_forall_not_mem]
        intro e he
        exact hCJ (mem_filter.mpr ⟨hC, ⟨e, he⟩⟩)
      have hinside : R ∩ inside g (insert v C) ⊆ inside g C := by
        intro e he
        by_contra hn
        have : e ∈ (R ∩ inside g (insert v C)) \ inside g C :=
          mem_sdiff.mpr ⟨he, hn⟩
        rw [hempty] at this
        exact not_mem_empty e this
      have heq : R ∩ inside g (insert v C) = R ∩ inside g C := by
        apply Subset.antisymm
        · exact fun e he => mem_inter.mpr ⟨(mem_inter.mp he).1, hinside he⟩
        · intro e he
          have hm := mem_inter.mp he
          have hi := mem_inside.mp hm.2
          exact mem_inter.mpr ⟨hm.1,
            mem_inside.mpr ⟨mem_insert_of_mem hi.1, mem_insert_of_mem hi.2⟩⟩
      rw [heq]
      have hCpos := (P.nonempty_of_mem_parts hC).card_pos
      by_cases hCone : C.card = 1
      · obtain ⟨x, rfl⟩ := card_eq_one.mp hCone
        have hz : inside g {x} = ∅ := by
          ext e
          simp only [mem_inside, mem_singleton, not_mem_empty, iff_false]
          exact fun h => hl e (h.1.trans h.2.symm)
        simp [hz]
      · have hCtwo : 2 ≤ C.card := by omega
        have hCS := hsparse C (hCU.trans (subset_insert v U)) hCtwo
        have hCR : (R ∩ inside g C).card ≤ (inside g C).card :=
          card_le_card inter_subset_right
        omega
  have hsum := sum_le_sum hpart
  have hleft := sum_inside_insert_part hl hv P hR hflat
  have hJsum : ∑ C ∈ P.parts, (if C ∈ J then 1 else 0) = J.card := by
    rw [← card_filter]
    congr 1
    ext C
    simp [J]
  have hconst : ∑ _C ∈ P.parts, 2 = 2 * P.parts.card := by simp [mul_comm]
  have hcards : ∑ C ∈ P.parts, 2 * C.card = 2 * U.card := by
    rw [← mul_sum, P.sum_card_parts]
  rw [sum_add_distrib, sum_add_distrib, hleft, hconst, hcards, hJsum] at hsum
  simpa [J] using hsum

private theorem shore_erase_joins
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) {A : Finset V} (ha : 4 ≤ A.card)
    (hac : 2 ≤ Aᶜ.card) (hd : (border g A).card = 6)
    (v : V) (hv : v ∈ A) :
    Joins g (inside g A) (A.erase v) := by
  let U := A.erase v
  let P := clusters g (inside g A) U
  have hvU : v ∉ U := by simp [U]
  have hAU : insert v U = A := insert_erase hv
  have hUcard : U.card = A.card - 1 := by simp [U, card_erase_of_mem hv]
  have hUne : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have := congrArg Finset.card h
    simp [hUcard] at this
    omega
  have hflat : ∀ e ∈ inside g A, (g e).1 ∈ U → (g e).2 ∈ U →
      P.part (g e).1 = P.part (g e).2 := by
    intro e he h1 h2
    have hrel : (paths g (inside g A) U).r (g e).1 (g e).2 := by
      intro f hf
      exact hf e (mem_inter.mpr ⟨he, mem_inside.mpr ⟨h1, h2⟩⟩)
    have hmem : (g e).2 ∈ P.part (g e).1 :=
      mem_part.mpr ⟨h1, h2, hrel⟩
    exact (P.part_eq_of_mem (P.part_mem.mpr h1) hmem).symm
  have hsparse : ∀ S : Finset V, S ⊆ insert v U → 2 ≤ S.card →
      (inside g S).card + 3 ≤ 2 * S.card := by
    intro S hS htwo
    apply inside_le_of_six hg hl h6 (hAU ▸ hS) hac htwo
  have hbound := component_edge_bound hl hvU P
    (show inside g A ⊆ inside g (insert v U) by rw [hAU]) hflat hsparse
  have hJle :
      (P.parts.filter fun C =>
        (((inside g A) ∩ inside g (insert v C)) \ inside g C).Nonempty).card ≤
        P.parts.card := card_le_card (filter_subset _ _)
  have hinside := inside_card_of_six hg hl hd
  have hparts : P.parts.card ≤ 1 := by omega
  have hpos : 0 < P.parts.card := by
    obtain ⟨u, hu⟩ := hUne
    exact card_pos.mpr ⟨P.part u, P.part_mem.mpr hu⟩
  apply (joins_iff hUne).mpr
  exact Nat.le_antisymm hparts hpos

omit [Fintype V] in
private theorem card_sub_one_le_of_joins_inside
    {F : Finset E} {U : Finset V} (hF : F ⊆ inside g U)
    (hJ : Joins g F U) : U.card - 1 ≤ F.card := by
  let d : ↑F → ↑U × ↑U := fun e =>
    (⟨(g e.val).1, (mem_inside.mp (hF e.property)).1⟩,
      ⟨(g e.val).2, (mem_inside.mp (hF e.property)).2⟩)
  have hc : Connected d univ := by
    intro f hf x y
    let q : V → Bool := fun z => if hz : z ∈ U then f ⟨z, hz⟩ else false
    have hq := hJ x.val x.property y.val y.property q (by
      intro e he
      have heF := (mem_inter.mp he).1
      let ee : ↑F := ⟨e, heF⟩
      have hi := mem_inside.mp (hF heF)
      have hh := hf ee (mem_univ _)
      simpa [q, d, ee, hi.1, hi.2] using hh)
    simpa [q, x.property, y.property] using hq
  have hr := connected_rank (ends := d) (S := ∅) (F := univ)
    (by simpa using hc) id (by simp)
  simpa using hr

/-- Each vertex of the shore can be omitted from one of the two disjoint trees. -/
theorem six_trees
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) {A : Finset V} (ha : 4 ≤ A.card)
    (hac : 2 ≤ Aᶜ.card) (hd : (border g A).card = 6)
    (v : V) (hv : v ∈ A) :
    ∃ F ⊆ inside g (A.erase v),
      Joins g F (A.erase v) ∧ Joins g (inside g A \ F) A ∧
        F.card = A.card - 2 := by
  classical
  let U := A.erase v
  have hvU : v ∉ U := by simp [U]
  have hAU : insert v U = A := insert_erase hv
  have hUcard : U.card = A.card - 1 := by simp [U, card_erase_of_mem hv]
  have hUne : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have hc := congrArg Finset.card h
    simp [hUcard] at hc
    omega
  let o : ↑U := ⟨hUne.choose, hUne.choose_spec⟩
  let rv : ↑A := ⟨v, hv⟩
  letI : Nonempty ↑A := ⟨rv⟩
  let ao : ↑A := ⟨o.val, (erase_subset v A) o.property⟩
  let IA := ↑(inside g A)
  let B := IA ⊕ Unit
  -- Both rows use the same vertices. A free edge attaches the omitted vertex in the second row.
  let G : Bool → B → ↑A × ↑A
    | true, .inl e =>
        (⟨(g e.val).1, (mem_inside.mp e.property).1⟩,
          ⟨(g e.val).2, (mem_inside.mp e.property).2⟩)
    | true, .inr _ => (rv, rv)
    | false, .inl e =>
        if he : e.val ∈ inside g U then
          (⟨(g e.val).1, (erase_subset v A) (mem_inside.mp he).1⟩,
            ⟨(g e.val).2, (erase_subset v A) (mem_inside.mp he).2⟩)
        else (ao, ao)
    | false, .inr _ => (rv, ao)
  let S : Bool → Finset B
    | false => {.inr ()}
    | true => ∅
  let cap : B → ℕ
    | .inl _ => 1
    | .inr _ => 0
  have hJU := shore_erase_joins hg hl h6 ha hac hd v hv
  have hJA : Joins g (inside g A) A := by
    rw [joins_iff_cut]
    intro C hC hCA hdisj
    have hz : (across g A C).card = 0 := by
      rw [card_eq_zero]
      exact eq_empty_iff_forall_not_mem.mpr fun e he => by
        have hm := mem_across.mp he
        exact disjoint_left.mp hdisj (mem_inside.mpr ⟨hm.1, hm.2.1⟩) he
    have hDne : (A \ C).Nonempty := by
      obtain ⟨x, hxA, hxC⟩ := exists_of_ssubset hCA
      exact ⟨x, mem_sdiff.mpr ⟨hxA, hxC⟩⟩
    have hAcpos : 0 < Aᶜ.card := by omega
    have hCcut : 4 ≤ (border g C).card := by
      rw [card_border_eq_boundary]
      obtain ⟨x, hx⟩ := hC
      obtain ⟨y, hy⟩ := card_pos.mp hAcpos
      have hyC : y ∉ C := fun h => mem_compl.mp hy (hCA.subset h)
      exact hg.cuts (fun z => decide (z ∈ C)) ⟨x, y, by simp [hx, hyC]⟩
    have hDcut : 4 ≤ (border g (A \ C)).card := by
      rw [card_border_eq_boundary]
      obtain ⟨x, hx⟩ := hDne
      obtain ⟨y, hy⟩ := card_pos.mp hAcpos
      exact hg.cuts (fun z => decide (z ∈ A \ C))
        ⟨x, y, by simp [hx, mem_compl.mp hy]⟩
    rw [border_decomp hCA.subset, hz] at hCcut
    rw [border_decomp sdiff_subset, across_flip, ports_compl hCA.subset, hz, hd] at hDcut
    omega
  have hall : ∀ b, Connected (G b) univ := by
    intro b f hf x y
    cases b with
    | false =>
        have hrv : f rv = f ao := by
          simpa [G] using hf (.inr ()) (mem_univ _)
        have hUconn (a b : ↑A) (haU : a.val ∈ U) (hbU : b.val ∈ U) : f a = f b := by
          let q : V → Bool := fun z => if hz : z ∈ U then
            f ⟨z, erase_subset v A hz⟩ else false
          have hq := hJU a.val haU b.val hbU q (by
            intro e he
            have hi := mem_inside.mp (mem_inter.mp he).2
            have hiU : (g e).1 ∈ U ∧ (g e).2 ∈ U := hi
            have heIA : e ∈ inside g A := mem_inside.mpr
              ⟨erase_subset v A hi.1, erase_subset v A hi.2⟩
            let ee : IA := ⟨e, heIA⟩
            have hee : ee.val ∈ inside g U := mem_inside.mpr hiU
            have hge : G false (.inl ee) =
                (⟨(g e).1, erase_subset v A hi.1⟩,
                  ⟨(g e).2, erase_subset v A hi.2⟩) := by
              simp only [G]
              rw [dif_pos hee]
            have hh := hf (.inl ee) (mem_univ _)
            rw [hge] at hh
            simp only [q, dif_pos hiU.1, dif_pos hiU.2]
            exact hh)
          simpa [q, haU, hbU] using hq
        by_cases hxv : x.val = v <;> by_cases hyv : y.val = v
        · have hxy : x = y := Subtype.ext (hxv.trans hyv.symm)
          exact congrArg f hxy
        · have hxrv : x = rv := Subtype.ext hxv
          exact (congrArg f hxrv).trans (hrv.trans
            (hUconn ao y o.property (mem_erase.mpr ⟨hyv, y.property⟩)))
        · have hyrv : y = rv := Subtype.ext hyv
          exact (hUconn x ao (mem_erase.mpr ⟨hxv, x.property⟩) o.property).trans
            (hrv.symm.trans (congrArg f hyrv.symm))
        · exact hUconn x y (mem_erase.mpr ⟨hxv, x.property⟩)
            (mem_erase.mpr ⟨hyv, y.property⟩)
    | true =>
        let q : V → Bool := fun z => if hz : z ∈ A then f ⟨z, hz⟩ else false
        have hq := hJA x.val x.property y.val y.property q (by
          intro e he
          let ee : IA := ⟨e, (mem_inter.mp he).1⟩
          have hi := mem_inside.mp (mem_inter.mp he).2
          simpa [q, G, ee, hi] using hf (.inl ee) (mem_univ _))
        simpa [q, x.property, y.property] using hq
  have hrank (Q : Finset B) :
      (∑ b, repairRank (G b) (S b) Q) ≤ ∑ e ∈ Q, cap e := by
    obtain ⟨f0, hf0, hr0⟩ := repair_rank_labels (hall false) (S false) Q
    obtain ⟨f1, hf1, hr1⟩ := repair_rank_labels (hall true) (S true) Q
    let K : Finset IA := univ.filter fun e => (Sum.inl e : B) ∈ Q
    let T : Finset IA := Kᶜ
    let R : Finset E := T.image Subtype.val
    let P := clusters g R U
    let J := P.parts.filter fun C =>
      ((R ∩ inside g (insert v C)) \ inside g C).Nonempty
    let l0 : V → ↑A := fun z => if hz : z ∈ U then
      f0 ⟨z, erase_subset v A hz⟩ else rv
    let l1 : V → ↑A := fun z => if hz : z ∈ A then f1 ⟨z, hz⟩ else rv
    have hRsub : R ⊆ inside g A := by
      intro e he
      obtain ⟨ee, _, rfl⟩ := mem_image.mp he
      exact ee.property
    have hRcard : R.card = T.card := card_image_of_injective _ Subtype.val_injective
    have hKT : K.card + T.card = (inside g A).card := by
      have hIA : Fintype.card IA = (inside g A).card := Fintype.card_coe _
      change K.card + Kᶜ.card = (inside g A).card
      rw [card_add_card_compl, hIA]
    have hfree {ee : IA} (heT : ee ∈ T) : (Sum.inl ee : B) ∉ Q := by
      have heK : ee ∉ K := mem_compl.mp heT
      simpa [K] using heK
    have hl0flat : ∀ e ∈ R ∩ inside g U, l0 (g e).1 = l0 (g e).2 := by
      intro e he
      obtain ⟨ee, heT, hee⟩ := mem_image.mp (mem_inter.mp he).1
      have hi := mem_inside.mp (mem_inter.mp he).2
      have heeq : ee.val = e := hee
      have heU : ee.val ∈ inside g U := heeq.symm ▸ mem_inside.mpr hi
      have hge : G false (.inl ee) =
          (⟨(g e).1, erase_subset v A hi.1⟩,
            ⟨(g e).2, erase_subset v A hi.2⟩) := by
        simp only [G]
        rw [dif_pos heU]
        subst e
        rfl
      have hh := hf0 (.inl ee) (.inr (hfree heT))
      rw [hge] at hh
      simp only [l0, dif_pos hi.1, dif_pos hi.2]
      exact hh
    have hl1flat : ∀ e ∈ R ∩ inside g U, l1 (g e).1 = l1 (g e).2 := by
      intro e he
      obtain ⟨ee, heT, hee⟩ := mem_image.mp (mem_inter.mp he).1
      have hi := mem_inside.mp (mem_inter.mp he).2
      have hiA : (g e).1 ∈ A ∧ (g e).2 ∈ A :=
        ⟨erase_subset v A hi.1, erase_subset v A hi.2⟩
      have hge : G true (.inl ee) =
          (⟨(g e).1, hiA.1⟩, ⟨(g e).2, hiA.2⟩) := by
        subst e
        rfl
      have hh := hf1 (.inl ee) (.inr (hfree heT))
      rw [hge] at hh
      simp only [l1, dif_pos hiA.1, dif_pos hiA.2]
      exact hh
    have hflat : ∀ e ∈ R, (g e).1 ∈ U → (g e).2 ∈ U →
        P.part (g e).1 = P.part (g e).2 := by
      intro e he h1 h2
      have hrel : (paths g R U).r (g e).1 (g e).2 := fun q hq =>
        hq e (mem_inter.mpr ⟨he, mem_inside.mpr ⟨h1, h2⟩⟩)
      have hm : (g e).2 ∈ P.part (g e).1 := mem_part.mpr ⟨h1, h2, hrel⟩
      exact (P.part_eq_of_mem (P.part_mem.mpr h1) hm).symm
    have hRinsert : R ⊆ inside g (insert v U) := by rwa [hAU]
    have hsparse : ∀ C : Finset V, C ⊆ insert v U → 2 ≤ C.card →
        (inside g C).card + 3 ≤ 2 * C.card := by
      intro C hC hc
      exact inside_le_of_six hg hl h6 (hAU ▸ hC) hac hc
    have hcount := component_edge_bound hl hvU P hRinsert hflat hsparse
    have hcount' : T.card + 2 * P.parts.card ≤ 2 * U.card + J.card := by
      simpa [J, hRcard] using hcount
    have hrv0 : f0 rv = f0 ao := by
      have hh := hf0 (.inr ()) (.inl (by simp [S]))
      simpa [G] using hh
    have hconst0 {x y : V} (hx : x ∈ U) (hy : y ∈ U)
        (hr : (paths g R U).r x y) : l0 x = l0 y :=
      eq_of_paths_flat hr hl0flat
    have hconst1 {x y : V} (hx : x ∈ U) (hy : y ∈ U)
        (hr : (paths g R U).r x y) : l1 x = l1 y :=
      eq_of_paths_flat hr hl1flat
    let rep (C : ↑P.parts) : V := (P.nonempty_of_mem_parts C.property).choose
    have hrepU (C : ↑P.parts) : rep C ∈ U :=
      P.le C.property (P.nonempty_of_mem_parts C.property).choose_spec
    have hsame0 (C : ↑P.parts) {x : V} (hx : x ∈ C.val) : l0 x = l0 (rep C) := by
      have hr : (paths g R U).r x (rep C) := by
        have hpartx := P.part_eq_of_mem C.property hx
        have hrepmem := (P.nonempty_of_mem_parts C.property).choose_spec
        have hm : rep C ∈ P.part x := by rwa [hpartx]
        exact (mem_part.mp hm).2.2
      exact hconst0 (P.le C.property hx) (hrepU C) hr
    have hsame1 (C : ↑P.parts) {x : V} (hx : x ∈ C.val) : l1 x = l1 (rep C) := by
      have hr : (paths g R U).r x (rep C) := by
        have hpartx := P.part_eq_of_mem C.property hx
        have hrepmem := (P.nonempty_of_mem_parts C.property).choose_spec
        have hm : rep C ∈ P.part x := by rwa [hpartx]
        exact (mem_part.mp hm).2.2
      exact hconst1 (P.le C.property hx) (hrepU C) hr
    let φ0 : ↑P.parts → ↑(univ.image f0) := fun C =>
      ⟨l0 (rep C), by
        refine mem_image.mpr ⟨⟨rep C, erase_subset v A (hrepU C)⟩, mem_univ _, ?_⟩
        simp [l0, hrepU C]⟩
    have hφ0 : Function.Surjective φ0 := by
      rintro ⟨y, hy⟩
      obtain ⟨z, _, hz⟩ := mem_image.mp hy
      by_cases hzv : z.val = v
      · let C : ↑P.parts := ⟨P.part o.val, P.part_mem.mpr o.property⟩
        refine ⟨C, Subtype.ext ?_⟩
        have hzrv : z = rv := Subtype.ext hzv
        change l0 (rep C) = y
        rw [← hz, hzrv, hrv0]
        have hs := hsame0 C (P.mem_part_self.mpr o.property)
        simpa [l0, o.property, ao] using hs.symm
      · have hzU : z.val ∈ U := mem_erase.mpr ⟨hzv, z.property⟩
        let C : ↑P.parts := ⟨P.part z.val, P.part_mem.mpr hzU⟩
        refine ⟨C, Subtype.ext ?_⟩
        change l0 (rep C) = y
        rw [← hz]
        have hs := hsame0 C (P.mem_part_self.mpr hzU)
        simpa [l0, hzU] using hs.symm
    have him0 : (univ.image f0).card ≤ P.parts.card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_le_of_surjective φ0 hφ0
    let PJ := P.parts \ J
    let φ1 : Option ↑PJ → ↑(univ.image f1)
      | none => ⟨f1 rv, mem_image.mpr ⟨rv, mem_univ _, rfl⟩⟩
      | some C => ⟨l1 (rep ⟨C.val, (mem_sdiff.mp C.property).1⟩), by
          refine mem_image.mpr ⟨⟨rep ⟨C.val, (mem_sdiff.mp C.property).1⟩,
            erase_subset v A (hrepU ⟨C.val, (mem_sdiff.mp C.property).1⟩)⟩, mem_univ _, ?_⟩
          simp [l1, erase_subset v A (hrepU ⟨C.val, (mem_sdiff.mp C.property).1⟩)]⟩
    have hφ1 : Function.Surjective φ1 := by
      rintro ⟨y, hy⟩
      obtain ⟨z, _, hz⟩ := mem_image.mp hy
      by_cases hzv : z.val = v
      · refine ⟨none, Subtype.ext ?_⟩
        have hzrv : z = rv := Subtype.ext hzv
        change f1 rv = y
        rw [← hz, hzrv]
      · have hzU : z.val ∈ U := mem_erase.mpr ⟨hzv, z.property⟩
        let C := P.part z.val
        have hCP : C ∈ P.parts := P.part_mem.mpr hzU
        by_cases hCJ : C ∈ J
        · obtain ⟨e, he⟩ := (mem_filter.mp hCJ).2
          have he' := mem_sdiff.mp he
          have heRI := mem_inter.mp he'.1
          have heR := heRI.1
          have hei := mem_inside.mp heRI.2
          have hnot := he'.2
          have hev : (g e).1 = v ∨ (g e).2 = v := by
            rcases mem_insert.mp hei.1 with h1 | h1 <;>
              rcases mem_insert.mp hei.2 with h2 | h2
            · exact Or.inl h1
            · exact Or.inl h1
            · exact Or.inr h2
            · exact (hnot (mem_inside.mpr ⟨h1, h2⟩)).elim
          obtain ⟨ee, heT, heeval⟩ := mem_image.mp heR
          have hAends := mem_inside.mp (hRsub heR)
          have hge : G true (.inl ee) =
              (⟨(g e).1, hAends.1⟩, ⟨(g e).2, hAends.2⟩) := by
            subst e
            rfl
          have hedge := hf1 (.inl ee) (.inr (hfree heT))
          rw [hge] at hedge
          have hedge' : l1 (g e).1 = l1 (g e).2 := by
            simpa [l1, hAends.1, hAends.2] using hedge
          have hzC : z.val ∈ C := P.mem_part_self.mpr hzU
          have hs := hsame1 ⟨C, hCP⟩ hzC
          refine ⟨none, Subtype.ext ?_⟩
          change f1 rv = y
          rw [← hz]
          rcases hev with h | h
          · have h2C : (g e).2 ∈ C := by
              rcases mem_insert.mp hei.2 with h2 | h2
              · exact (hl e (h.trans h2.symm)).elim
              · exact h2
            have hs2 := hsame1 ⟨C, hCP⟩ h2C
            have hh : f1 z = f1 rv := by
              simpa [l1, hAends.1, hAends.2, h, hv, rv] using
                hs.trans (hs2.symm.trans hedge'.symm)
            exact hh.symm
          · have h1C : (g e).1 ∈ C := by
              rcases mem_insert.mp hei.1 with h1 | h1
              · exact (hl e (h1.trans h.symm)).elim
              · exact h1
            have hs1 := hsame1 ⟨C, hCP⟩ h1C
            have hh : f1 z = f1 rv := by
              simpa [l1, hAends.1, hAends.2, h, hv, rv] using
                hs.trans (hs1.symm.trans hedge')
            exact hh.symm
        · let D : ↑PJ := ⟨C, mem_sdiff.mpr ⟨hCP, hCJ⟩⟩
          refine ⟨some D, Subtype.ext ?_⟩
          change l1 (rep ⟨C, hCP⟩) = y
          rw [← hz]
          have hs := hsame1 ⟨C, hCP⟩ (P.mem_part_self.mpr hzU)
          simpa [l1, hzU, D] using hs.symm
    have him1 : (univ.image f1).card ≤ PJ.card + 1 := by
      have hc := Fintype.card_le_of_surjective φ1 hφ1
      rw [Fintype.card_option, Fintype.card_coe, Fintype.card_coe] at hc
      omega
    have hJsub : J ⊆ P.parts := filter_subset _ _
    have hPJ : PJ.card + J.card = P.parts.card := by
      simpa [PJ] using card_sdiff_add_card_eq_card hJsub
    have hinside := inside_card_of_six hg hl hd
    have hcap : (∑ e ∈ Q, cap e) = K.card := by
      rw [← univ_inter Q, ← sum_ite_mem, Fintype.sum_sum_type]
      simp only [cap, Fintype.sum_unique, ite_self, add_zero]
      rw [card_eq_sum_ite]
      apply sum_congr rfl
      intro e _
      simp only [K, mem_filter, mem_univ, true_and]
    rw [Fintype.sum_bool, hcap, ← hr0, ← hr1]
    omega
  obtain ⟨W, hW, huse⟩ := repair_pack hall hrank
  have hart (b : Bool) : (Sum.inr () : B) ∉ W b := by
    intro he
    have hu := huse (Sum.inr () : B)
    rw [Fintype.sum_bool] at hu
    cases b <;> simp [cap, he] at hu
  let WF : Finset IA := univ.filter fun e =>
    e.val ∈ inside g U ∧ (Sum.inl e : B) ∈ W false
  let WH : Finset IA := univ.filter fun e => (Sum.inl e : B) ∈ W true
  let F : Finset E := WF.image Subtype.val
  let H : Finset E := WH.image Subtype.val
  have hFsub : F ⊆ inside g U := by
    intro e he
    obtain ⟨ee, heW, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp heW).2.1
  have hHsub : H ⊆ inside g A := by
    intro e he
    obtain ⟨ee, _, rfl⟩ := mem_image.mp he
    exact ee.property
  have hJF : Joins g F U := by
    intro x hx y hy q hq
    let f : ↑A → Bool := fun z => if z.val = v then q o.val else q z.val
    have hf : ∀ e ∈ S false ∪ W false,
        f (G false e).1 = f (G false e).2 := by
      intro e he
      rcases e with ee | u
      · have heW : (Sum.inl ee : B) ∈ W false := by
          rcases mem_union.mp he with heS | heW
          · simp [S] at heS
          · exact heW
        by_cases heU : ee.val ∈ inside g U
        · have heWF : ee ∈ WF := mem_filter.mpr ⟨mem_univ _, heU, heW⟩
          have heF : ee.val ∈ F := mem_image_of_mem Subtype.val heWF
          have hi := mem_inside.mp heU
          have h1v : (g ee.val).1 ≠ v := fun h =>
            hvU (h ▸ hi.1)
          have h2v : (g ee.val).2 ≠ v := fun h =>
            hvU (h ▸ hi.2)
          have hh := hq ee.val (mem_inter.mpr ⟨heF, heU⟩)
          simp only [G]
          rw [dif_pos heU]
          simpa [f, h1v, h2v] using hh
        · simp only [G]
          rw [dif_neg heU]
      · have hov : o.val ≠ v := fun h => hvU (h ▸ o.property)
        simp [G, f, rv, ao, hov]
    have hh := hW false f hf
    have hxv : x ≠ v := (mem_erase.mp hx).1
    have hyv : y ≠ v := (mem_erase.mp hy).1
    simpa [f, hxv, hyv] using
      hh ⟨x, erase_subset v A hx⟩ ⟨y, erase_subset v A hy⟩
  have hJH : Joins g H A := by
    intro x hx y hy q hq
    let f : ↑A → Bool := fun z => q z.val
    have hf : ∀ e ∈ S true ∪ W true,
        f (G true e).1 = f (G true e).2 := by
      intro e he
      have heW : e ∈ W true := by simpa [S] using he
      rcases e with ee | u
      · have heWH : ee ∈ WH := mem_filter.mpr ⟨mem_univ _, heW⟩
        have heH : ee.val ∈ H := mem_image_of_mem Subtype.val heWH
        have hh := hq ee.val (mem_inter.mpr ⟨heH, ee.property⟩)
        simpa [G, f] using hh
      · exact (hart true heW).elim
    have hh := hW true f hf
    simpa [f] using hh ⟨x, hx⟩ ⟨y, hy⟩
  have hFH : Disjoint F H := by
    rw [disjoint_left]
    intro e heF heH
    obtain ⟨ef, hef, hfe⟩ := mem_image.mp heF
    obtain ⟨eh, heh, hhe⟩ := mem_image.mp heH
    have heq : ef = eh := Subtype.ext (hfe.trans hhe.symm)
    subst eh
    have hfW := (mem_filter.mp hef).2.2
    have hhW := (mem_filter.mp heh).2
    have hu := huse (Sum.inl ef : B)
    rw [Fintype.sum_bool] at hu
    simp [cap, hfW, hhW] at hu
  have hFlow : U.card - 1 ≤ F.card :=
    card_sub_one_le_of_joins_inside hFsub hJF
  have hHlow : A.card - 1 ≤ H.card :=
    card_sub_one_le_of_joins_inside hHsub hJH
  have hsum : F.card + H.card ≤ (inside g A).card := by
    rw [← card_union_of_disjoint hFH]
    apply card_le_card
    apply union_subset _ hHsub
    intro e he
    have hi := mem_inside.mp (hFsub he)
    exact mem_inside.mpr ⟨erase_subset v A hi.1, erase_subset v A hi.2⟩
  have hinside := inside_card_of_six hg hl hd
  have hFcard : F.card = A.card - 2 := by
    omega
  have hHcomp : H ⊆ inside g A \ F := by
    intro e he
    exact mem_sdiff.mpr ⟨hHsub he, disjoint_left.mp hFH.symm he⟩
  exact ⟨F, hFsub, hJF, joins_mono hJH hHcomp, hFcard⟩

end

#print axioms six_trees

end RailBridge.Paired
