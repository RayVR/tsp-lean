import Prescribed.Separators

/-!
# Opposite pockets in a joined shore

Two pockets with opposite external vertices cannot occur in one joined shore.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private theorem corridor_cross_from {C : Finset V} {x : V} (hxC : x ∉ C) {e : E}
    (he : e ∈ star g x ∩ border g C) :
    ((g e).1 = x ∧ (g e).2 ∈ C) ∨ ((g e).2 = x ∧ (g e).1 ∈ C) := by
  obtain ⟨hex, heC⟩ := mem_inter.mp he
  rcases hge : g e with ⟨a, d⟩
  simp only [star, mem_filter, mem_univ, true_and, hge] at hex
  simp only [mem_border, hge] at heC
  by_cases hax : a = x <;> by_cases hdx : d = x
  · simp [hax, hdx] at hex
  · exact Or.inl ⟨hax, by
      by_contra hdC
      exact heC (by simp [hax, hxC, hdC])⟩
  · exact Or.inr ⟨hdx, by
      by_contra haC
      exact heC (by simp [hdx, hxC, haC])⟩
  · simp [hax, hdx] at hex

/-- A pocket touches one external vertex and does not touch a second external vertex. -/
def Pocket (g : E → V × V) (U : Finset V) (s p q : V) : Prop :=
  ∃ z ∈ U, ∃ C : Finset V,
    C ⊆ U ∧ s ∉ C ∧ z ∉ C ∧
    (∃ u ∈ C, Touch g u p) ∧
    (∀ u ∈ C, ¬ Touch g u q) ∧
    ∀ v ∈ C, ∀ w ∈ U, Touch g v w → w ∈ C ∨ w = z

private theorem pocket_facts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    {U : Finset V} {s x y b z : V} {C : Finset V}
    (hs : s ∈ U) (hxU : x ∉ U) (hyU : y ∉ U) (hbU : b ∉ U)
    (hxy : x ≠ y) (hxb : x ≠ b)
    (hx : (star g x ∩ border g U).card ≤ 2)
    (hb : (star g b ∩ border g (U.erase s)).card ≤ 2)
    (hex : ∀ u ∈ U, u ≠ s → ∀ v, Touch g u v →
      v ∈ U ∨ v = x ∨ v = y ∨ v = b)
    (hzU : z ∈ U) (hCU : C ⊆ U) (hsC : s ∉ C) (hzC : z ∉ C)
    (htx : ∃ u ∈ C, Touch g u x) (hty : ∀ u ∈ C, ¬ Touch g u y)
    (hclose : ∀ v ∈ C, ∀ w ∈ U, Touch g v w → w ∈ C ∨ w = z) :
    Joins g univ C ∧
      (star g x ∩ border g C).card = 2 ∧
      (star g b ∩ border g C).card = 2 := by
  classical
  let Z := star g z ∩ border g C
  let X := star g x ∩ border g C
  let B := star g b ∩ border g C
  have hzx : z ≠ x := fun h => hxU (h ▸ hzU)
  have hzb : z ≠ b := fun h => hbU (h ▸ hzU)
  have hxC : x ∉ C := fun h => hxU (hCU h)
  have hyC : y ∉ C := fun h => hyU (hCU h)
  have hbC : b ∉ C := fun h => hbU (hCU h)
  have hnear {v : V} (hv : v ∈ C) {w : V} (ht : Touch g v w) :
      w ∈ C ∨ w = z ∨ w = x ∨ w = b := by
    have hvU := hCU hv
    have hvs : v ≠ s := fun h => hsC (h ▸ hv)
    rcases hex v hvU hvs w ht with hwU | hwx | hwy | hwb
    · rcases hclose v hv w hwU ht with hwC | hwz
      · exact Or.inl hwC
      · exact Or.inr (Or.inl hwz)
    · exact Or.inr (Or.inr (Or.inl hwx))
    · have hty' : Touch g v y := by simpa [hwy] using ht
      exact (hty v hv hty').elim
    · exact Or.inr (Or.inr (Or.inr hwb))
  have hcover : border g C ⊆ (Z ∪ X) ∪ B := by
    intro e he
    have hcut := mem_border.mp he
    by_cases h1 : (g e).1 ∈ C
    · have h2 : (g e).2 ∉ C := fun h => hcut ⟨fun _ => h, fun _ => h1⟩
      rcases hnear h1 (Touch.ends e (hl e)) with hC | hz | hx' | hb'
      · exact (h2 hC).elim
      · apply mem_union_left B
        apply mem_union_left X
        exact mem_inter.mpr ⟨hz ▸ star_right hl e, he⟩
      · apply mem_union_left B
        apply mem_union_right Z
        exact mem_inter.mpr ⟨hx' ▸ star_right hl e, he⟩
      · apply mem_union_right (Z ∪ X)
        exact mem_inter.mpr ⟨hb' ▸ star_right hl e, he⟩
    · have h2 : (g e).2 ∈ C := Classical.byContradiction fun hn =>
        hcut ⟨fun h => (h1 h).elim, fun h => (hn h).elim⟩
      rcases hnear h2 (Touch.ends e (hl e)).symm with hC | hz | hx' | hb'
      · exact (h1 hC).elim
      · apply mem_union_left B
        apply mem_union_left X
        exact mem_inter.mpr ⟨hz ▸ star_left hl e, he⟩
      · apply mem_union_left B
        apply mem_union_right Z
        exact mem_inter.mpr ⟨hx' ▸ star_left hl e, he⟩
      · apply mem_union_right (Z ∪ X)
        exact mem_inter.mpr ⟨hb' ▸ star_left hl e, he⟩
  have disjoint_at {u v : V} (huC : u ∉ C) (hvC : v ∉ C) (huv : u ≠ v) :
      Disjoint (star g u ∩ border g C) (star g v ∩ border g C) := by
    rw [disjoint_left]
    intro e heu hev
    have heC := mem_border.mp (mem_inter.mp heu).2
    have heuv : e ∈ star g u ∩ star g v :=
      mem_inter.mpr ⟨(mem_inter.mp heu).1, (mem_inter.mp hev).1⟩
    rcases star_inter_ends huv heuv with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      simp [h₁,h₂,huC,hvC] at heC
  have hdZX : Disjoint Z X := disjoint_at hzC hxC hzx
  have hdZB : Disjoint Z B := disjoint_at hzC hbC hzb
  have hdXB : Disjoint X B := disjoint_at hxC hbC hxb
  have heq : border g C = (Z ∪ X) ∪ B :=
    Subset.antisymm hcover
      (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right)
  have hcard : (border g C).card = Z.card + X.card + B.card := by
    rw [heq, card_union_of_disjoint (disjoint_union_left.mpr ⟨hdZB, hdXB⟩),
      card_union_of_disjoint hdZX]
  obtain ⟨c, hcC, _⟩ := htx
  have hCtwo : 2 ≤ C.card := by
    by_cases htwo : 2 ≤ C.card
    · exact htwo
    exfalso
    have hCcard : C.card = 1 := by
      have := card_pos.mpr ⟨c, hcC⟩
      omega
    obtain ⟨v, hCv⟩ := card_eq_one.mp hCcard
    have hborder : border g C = star g v := by
      rw [hCv]
      ext e
      simp only [mem_border, mem_singleton, star, mem_filter, mem_univ, true_and]
      by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v <;> simp [h1, h2, hl e]
    have hzv : z ≠ v := by intro h; apply hzC; rw [hCv]; simp [h]
    have hxv : x ≠ v := by intro h; apply hxC; rw [hCv]; simp [h]
    have hbv : b ≠ v := by intro h; apply hbC; rw [hCv]; simp [h]
    have hsimple := h6.simple hg hn
    have hZle : Z.card ≤ 1 := by simpa [Z, hborder] using hsimple z v hzv
    have hXle : X.card ≤ 1 := by simpa [X, hborder] using hsimple x v hxv
    have hBle : B.card ≤ 1 := by simpa [B, hborder] using hsimple b v hbv
    have hfour : (border g C).card = 4 := by rw [hborder, hg.degree]
    omega
  have hsx : s ≠ x := fun h => hxU (h ▸ hs)
  have hCcomp : 2 ≤ Cᶜ.card := by
    calc
      2 = ({s, x} : Finset V).card := (card_pair hsx).symm
      _ ≤ Cᶜ.card := card_le_card (by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        simp only [mem_compl]
        rcases hv with rfl | rfl
        · exact hsC
        · exact hxC)
  have hICard : 2 ≤ (insert z C).card := by
    rw [card_insert_of_not_mem hzC]
    omega
  have hIcomp : 2 ≤ (insert z C)ᶜ.card := by
    calc
      2 = ({x, y} : Finset V).card := (card_pair hxy).symm
      _ ≤ (insert z C)ᶜ.card := card_le_card (by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        simp only [mem_compl, mem_insert]
        rcases hv with rfl | rfl
        · intro h
          exact h.elim (fun hxz => hzx hxz.symm) hxC
        · intro h
          exact h.elim (fun hyz => hyU (hyz ▸ hzU)) hyC)
  have hC6 : 6 ≤ (border g C).card := by
    rw [card_border_boundary]
    exact h6 C hCtwo hCcomp
  have hI6 : 6 ≤ (border g (insert z C)).card := by
    rw [card_border_boundary]
    exact h6 (insert z C) hICard hIcomp
  have hXle : X.card ≤ 2 :=
    (card_le_card (root_border_mono (fun h => hxU (hCU h)) hxU hCU)).trans hx
  have hCerase : C ⊆ U.erase s := by
    intro v hv
    exact mem_erase.mpr ⟨fun h => hsC (h ▸ hv), hCU hv⟩
  have hbErase : b ∉ U.erase s := by simp [hbU]
  have hBle : B.card ≤ 2 :=
    (card_le_card (root_border_mono (fun h => hbErase (hCerase h)) hbErase hCerase)).trans hb
  have hmove := moved_border (g := g) C hzC
  rw [hg.degree z] at hmove
  change (border g (insert z C)).card + 2 * Z.card = (border g C).card + 4 at hmove
  have hXeq : X.card = 2 := by omega
  have hBeq : B.card = 2 := by omega
  have hborder6 : (border g C).card = 6 := by omega
  have hjoin : Joins g univ C := by
    rw [joins_iff_cut]
    intro A hA hAC hdisj
    have hD : (C \ A).Nonempty := by
      obtain ⟨v, hvC, hvA⟩ := exists_of_ssubset hAC
      exact ⟨v, mem_sdiff.mpr ⟨hvC, hvA⟩⟩
    obtain ⟨u, huA⟩ := hA
    obtain ⟨v, hvD⟩ := hD
    have hA4 : 4 ≤ (border g A).card := by
      rw [card_border_boundary]
      exact hg.cuts (fun w => decide (w ∈ A))
        ⟨u, v, by simp [huA, (mem_sdiff.mp hvD).2]⟩
    have hD4 : 4 ≤ (border g (C \ A)).card := by
      rw [card_border_boundary]
      exact hg.cuts (fun w => decide (w ∈ C \ A))
        ⟨v, u, by simp [hvD, huA, hAC.subset huA]⟩
    obtain ⟨hparts, hpartsEq⟩ := border_partition hAC.subset hdisj
    have hcards := congrArg Finset.card hpartsEq
    rw [card_union_of_disjoint hparts, hborder6] at hcards
    omega
  exact ⟨hjoin, hXeq, hBeq⟩

/-- A joined shore cannot contain pockets with opposite external vertices. -/
theorem not_opposite_pockets (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (U : Finset V) (s p q b : V) (hu : Joins g univ U) (hs : s ∈ U)
    (hpU : p ∉ U) (hqU : q ∉ U) (hbU : b ∉ U)
    (hpq : p ≠ q) (hpb : p ≠ b) (hqb : q ≠ b)
    (hp : (star g p ∩ border g U).card ≤ 2)
    (hq : (star g q ∩ border g U).card ≤ 2)
    (hb : (star g b ∩ border g (U.erase s)).card ≤ 2)
    (hex : ∀ u ∈ U, u ≠ s → ∀ v, Touch g u v →
      v ∈ U ∨ v = p ∨ v = q ∨ v = b) :
    ¬ (Pocket g U s p q ∧ Pocket g U s q p) := by
  classical
  rintro ⟨hP, hQ⟩
  obtain ⟨z, hzU, C, hCU, hsC, hzC, htp, htq, hcloseC⟩ := hP
  obtain ⟨z', hz'U, D, hDU, hsD, hz'D, htq', htp', hcloseD⟩ := hQ
  have hCerase : C ⊆ U.erase s := by
    intro v hv
    exact mem_erase.mpr ⟨fun h => hsC (h ▸ hv), hCU hv⟩
  have hDerase : D ⊆ U.erase s := by
    intro v hv
    exact mem_erase.mpr ⟨fun h => hsD (h ▸ hv), hDU hv⟩
  obtain ⟨hJC, hCp, hCb⟩ := pocket_facts hg hl h6 hn hs hpU hqU hbU hpq hpb hp hb hex
    hzU hCU hsC hzC htp htq hcloseC
  have hex' : ∀ u ∈ U, u ≠ s → ∀ v, Touch g u v →
      v ∈ U ∨ v = q ∨ v = p ∨ v = b := by
    intro u huU hus v ht
    rcases hex u huU hus v ht with hvU | hvp | hvq | hvb
    · exact Or.inl hvU
    · exact Or.inr (Or.inr (Or.inl hvp))
    · exact Or.inr (Or.inl hvq)
    · exact Or.inr (Or.inr (Or.inr hvb))
  obtain ⟨hJD, hDq, hDb⟩ := pocket_facts hg hl h6 hn hs hqU hpU hbU hpq.symm hqb
    hq hb hex' hz'U hDU hsD hz'D htq' htp' hcloseD
  let G := star g b ∩ border g (U.erase s)
  let BC := star g b ∩ border g C
  let BD := star g b ∩ border g D
  have hbErase : b ∉ U.erase s := by simp [hbU]
  have hBCsub : BC ⊆ G := root_border_mono (fun h => hbErase (hCerase h)) hbErase hCerase
  have hBDsub : BD ⊆ G := root_border_mono (fun h => hbErase (hDerase h)) hbErase hDerase
  have hBCcard : BC.card = 2 := hCb
  have hBDcard : BD.card = 2 := hDb
  have hGle : G.card ≤ 2 := by exact hb
  have hBCG : BC = G := eq_of_subset_of_card_le hBCsub (by
    omega)
  have hBDG : BD = G := eq_of_subset_of_card_le hBDsub (by
    omega)
  have hBCBD : BC = BD := hBCG.trans hBDG.symm
  obtain ⟨e, heBC⟩ := card_pos.mp (show 0 < BC.card by omega)
  have heBD : e ∈ BD := by rwa [← hBCBD]
  have hbC : b ∉ C := fun h => hbU (hCU h)
  have hbD : b ∉ D := fun h => hbU (hDU h)
  obtain ⟨v, hvC, hvD⟩ : ∃ v, v ∈ C ∧ v ∈ D := by
    rcases corridor_cross_from hbC heBC with hC | hC <;>
      rcases corridor_cross_from hbD heBD with hD | hD
    · exact ⟨(g e).2, hC.2, hD.2⟩
    · exact (hl e (hC.1.trans hD.1.symm)).elim
    · exact (hl e (hD.1.trans hC.1.symm)).elim
    · exact ⟨(g e).1, hC.2, hD.2⟩
  have contained (A K : Finset V) (a : V) (hAU : A ⊆ U) (haA : a ∉ A)
      (hclose : ∀ v ∈ K, ∀ w ∈ U, Touch g v w → w ∈ K ∨ w = a)
      (hJA : Joins g univ A) {v : V} (hvA : v ∈ A) (hvK : v ∈ K) :
      A ⊆ K := by
    intro u huA
    have heq := hJA v hvA u huA (fun w => decide (w ∈ K)) (by
      intro d hd
      obtain ⟨hdU, hdA⟩ := mem_inter.mp hd
      obtain ⟨h1A, h2A⟩ := mem_inside.mp hdA
      have h1U := hAU h1A
      have h2U := hAU h2A
      by_cases h1K : (g d).1 ∈ K
      · rcases hclose _ h1K _ h2U (Touch.ends d (hl d)) with h2K | h2a
        · simp [h1K, h2K]
        · exact (haA (h2a ▸ h2A)).elim
      · by_cases h2K : (g d).2 ∈ K
        · rcases hclose _ h2K _ h1U (Touch.ends d (hl d)).symm with h1K' | h1a
          · exact (h1K h1K').elim
          · exact (haA (h1a ▸ h1A)).elim
        · simp [h1K, h2K])
    by_cases huK : u ∈ K
    · exact huK
    · simp [hvK, huK] at heq
  have hzD : z ∈ D := by
    by_cases hzD : z ∈ D
    · exact hzD
    · exfalso
      have hDC : D ⊆ C := contained D C z hDU hzD hcloseC hJD hvD hvC
      obtain ⟨d, hdD, hdq⟩ := htq'
      exact htq d (hDC hdD) hdq
  have hz'C : z' ∈ C := by
    by_cases hz'C : z' ∈ C
    · exact hz'C
    · exfalso
      have hCD : C ⊆ D := contained C D z' hCU hz'C hcloseD hJC hvC hvD
      obtain ⟨c, hcC, hcp⟩ := htp
      exact htp' c (hCD hcC) hcp
  obtain ⟨c, hcC, _⟩ := htp
  have heq := hu c (hCU hcC) s hs (fun w => decide (w ∈ C ∪ D)) (by
    intro d hd
    obtain ⟨hdU, hdInside⟩ := mem_inter.mp hd
    obtain ⟨h1U, h2U⟩ := mem_inside.mp hdInside
    by_cases h1 : (g d).1 ∈ C ∪ D
    · rcases mem_union.mp h1 with h1C | h1D
      · rcases hcloseC _ h1C _ h2U (Touch.ends d (hl d)) with h2C | h2z
        · simp [h1, mem_union_left D h2C]
        · simp [h1, mem_union_right C (h2z ▸ hzD)]
      · rcases hcloseD _ h1D _ h2U (Touch.ends d (hl d)) with h2D | h2z
        · simp [h1, mem_union_right C h2D]
        · simp [h1, mem_union_left D (h2z ▸ hz'C)]
    · by_cases h2 : (g d).2 ∈ C ∪ D
      · rcases mem_union.mp h2 with h2C | h2D
        · rcases hcloseC _ h2C _ h1U (Touch.ends d (hl d)).symm with h1C | h1z
          · exact (h1 (mem_union_left D h1C)).elim
          · exact (h1 (mem_union_right C (h1z ▸ hzD))).elim
        · rcases hcloseD _ h2D _ h1U (Touch.ends d (hl d)).symm with h1D | h1z
          · exact (h1 (mem_union_right C h1D)).elim
          · exact (h1 (mem_union_left D (h1z ▸ hz'C))).elim
      · simp [h1, h2])
  have hcUnion : c ∈ C ∪ D := mem_union_left D hcC
  have hsUnion : s ∉ C ∪ D := by simp [hsC, hsD]
  simp [hcUnion, hsUnion] at heq

#print axioms not_opposite_pockets

end
end RailBridge.Paired
