import CayleyCut

/-!
Vertex connectivity of a finite Cayley graph of involutions.

This file proves a lower bound for a finite group `G` and an injective map `g : Fin D → G`.
Each generator `g i` is an involution not equal to `1`, and `Set.range g` generates `G`.
For each nonempty subset `A` with `nbr g A ≠ Finset.univ`, `D + 1 ≤ 2 * ((nbr g A).card - A.card)`.
-/

namespace CayleyVertex

open Finset

/-- Closed neighborhood of `A` for the generators `g`. -/
def nbr {G : Type} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A : Finset G) : Finset G :=
  A ∪ ((A ×ˢ Finset.univ).image fun z => z.1 * g z.2)

/-- Membership test for the closed neighborhood `nbr g A`. -/
theorem mem_nbr {G : Type} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A : Finset G) {y : G} :
    y ∈ nbr g A ↔ y ∈ A ∨ ∃ x ∈ A, ∃ i : Fin D, x * g i = y := by
  simp only [nbr, mem_union, mem_image, mem_product, mem_univ, and_true, Prod.exists]
  constructor
  · rintro (hy | ⟨x, i, hx, hEq⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨x, hx, i, hEq⟩
  · rintro (hy | ⟨x, hx, i, hEq⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨x, i, hx, hEq⟩

/-- Each set is a subset of its closed neighborhood. -/
theorem subset_nbr {G : Type} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A : Finset G) :
    A ⊆ nbr g A :=
  subset_union_left

/-- The closed neighborhood is monotone. -/
theorem nbr_mono {G : Type} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) {A B : Finset G} (hAB : A ⊆ B) :
    nbr g A ⊆ nbr g B := by
  intro y hy
  rw [mem_nbr] at hy ⊢
  rcases hy with hyA | ⟨x, hxA, i, rfl⟩
  · exact Or.inl (hAB hyA)
  · exact Or.inr ⟨x, hAB hxA, i, rfl⟩

/-- The closed neighborhood of a union is the union of the closed neighborhoods. -/
theorem nbr_union {G : Type} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A B : Finset G) :
    nbr g (A ∪ B) = nbr g A ∪ nbr g B := by
  ext y
  simp only [mem_nbr, mem_union]
  constructor
  · rintro ((hyA | hyB) | ⟨x, hxA | hxB, i, rfl⟩)
    · exact Or.inl (Or.inl hyA)
    · exact Or.inr (Or.inl hyB)
    · exact Or.inl (Or.inr ⟨x, hxA, i, rfl⟩)
    · exact Or.inr (Or.inr ⟨x, hxB, i, rfl⟩)
  · rintro ((hyA | ⟨x, hxA, i, rfl⟩) | (hyB | ⟨x, hxB, i, rfl⟩))
    · exact Or.inl (Or.inl hyA)
    · exact Or.inr ⟨x, Or.inl hxA, i, rfl⟩
    · exact Or.inl (Or.inr hyB)
    · exact Or.inr ⟨x, Or.inr hxB, i, rfl⟩

/-- The closed neighborhood of an intersection is a subset of the intersection of the closed neighborhoods. -/
theorem nbr_inter_subset {G : Type} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A B : Finset G) :
    nbr g (A ∩ B) ⊆ nbr g A ∩ nbr g B :=
  subset_inter (nbr_mono g inter_subset_left) (nbr_mono g inter_subset_right)

/-- Left multiplication of `A` maps the closed neighborhood by left multiplication. -/
theorem nbr_image_mul_left {G : Type} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (t : G) (A : Finset G) :
    nbr g (A.image (t * ·)) = (nbr g A).image (t * ·) := by
  ext y
  simp only [mem_nbr, mem_image]
  constructor
  · rintro (⟨x, hxA, rfl⟩ | ⟨u, ⟨x, hxA, rfl⟩, i, rfl⟩)
    · exact ⟨x, Or.inl hxA, rfl⟩
    · exact ⟨x * g i, Or.inr ⟨x, hxA, i, rfl⟩, (mul_assoc t x (g i)).symm⟩
  · rintro ⟨w, hw | ⟨x, hxA, i, rfl⟩, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨t * x, ⟨x, hxA, rfl⟩, i, mul_assoc t x (g i)⟩

/-- The closed neighborhood of `(nbr g A)ᶜ` is a subset of `Aᶜ`. -/
theorem nbr_compl_subset {G : Type} [Group G] [Fintype G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (hinv : ∀ i, g i * g i = 1) (A : Finset G) :
    nbr g (nbr g A)ᶜ ⊆ Aᶜ := by
  intro y hy
  rw [mem_compl]
  intro hyA
  rw [mem_nbr] at hy
  rcases hy with hyc | ⟨c, hc, i, hci⟩
  · exact (mem_compl.mp hyc) (subset_nbr g A hyA)
  · apply mem_compl.mp hc
    rw [mem_nbr]
    refine Or.inr ⟨y, hyA, i, ?_⟩
    rw [← hci, mul_assoc, hinv i, mul_one]

/-- The cardinality of the vertex boundary is submodular. -/
theorem boundary_submodular {G : Type} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A B : Finset G) :
    ((nbr g (A ∪ B)).card - (A ∪ B).card) + ((nbr g (A ∩ B)).card - (A ∩ B).card) ≤
      ((nbr g A).card - A.card) + ((nbr g B).card - B.card) := by
  have h1 : (A ∪ B).card ≤ (nbr g (A ∪ B)).card := card_le_card (subset_nbr g (A ∪ B))
  have h2 : (A ∩ B).card ≤ (nbr g (A ∩ B)).card := card_le_card (subset_nbr g (A ∩ B))
  have h3 : A.card ≤ (nbr g A).card := card_le_card (subset_nbr g A)
  have h4 : B.card ≤ (nbr g B).card := card_le_card (subset_nbr g B)
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card := card_union_add_card_inter A B
  have hnbr_sum : (nbr g (A ∪ B)).card + (nbr g (A ∩ B)).card ≤
      (nbr g A).card + (nbr g B).card := by
    calc
      (nbr g (A ∪ B)).card + (nbr g (A ∩ B)).card
          ≤ (nbr g A ∪ nbr g B).card + (nbr g A ∩ nbr g B).card := by
            rw [nbr_union]
            exact Nat.add_le_add_left (card_le_card (nbr_inter_subset g A B)) _
      _ = (nbr g A).card + (nbr g B).card := card_union_add_card_inter (nbr g A) (nbr g B)
  omega

/-- The vertex `x` and all `D` neighbors of `x` have cardinality `D + 1`. -/
private theorem card_star {G : Type} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (hne : ∀ i, g i ≠ 1) (hinj : Function.Injective g) (x : G) :
    (insert x ((Finset.univ : Finset (Fin D)).image fun i => x * g i)).card = D + 1 := by
  have hx_not : x ∉ (Finset.univ : Finset (Fin D)).image (fun i => x * g i) := by
    intro hmem
    rcases mem_image.mp hmem with ⟨i, _, hi⟩
    have hi' : x * g i = x * 1 := by simpa using hi
    exact hne i (mul_left_cancel hi')
  have hinj_x : Function.Injective (fun i : Fin D => x * g i) :=
    (mul_right_injective x).comp hinj
  rw [card_insert_of_not_mem hx_not, card_image_of_injective _ hinj_x]
  simp

/-- The vertex `x` and all `D` neighbors of `x` are in `nbr g A` when `x ∈ A`. -/
private theorem star_subset_nbr {G : Type} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) {A : Finset G} {x : G} (hx : x ∈ A) :
    insert x ((Finset.univ : Finset (Fin D)).image fun i => x * g i) ⊆ nbr g A := by
  intro y hy
  rw [mem_nbr]
  rcases mem_insert.mp hy with rfl | hyi
  · exact Or.inl hx
  · rcases mem_image.mp hyi with ⟨i, _, rfl⟩
    exact Or.inr ⟨x, hx, i, rfl⟩

/-- For each nonempty subset `A` with `nbr g A ≠ Finset.univ`, `D + 1 ≤ 2 * ((nbr g A).card - A.card)`. -/
theorem vertex_bound {G : Type} [Group G] [Fintype G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G)
    (hinv : ∀ i, g i * g i = 1)
    (hne : ∀ i, g i ≠ 1)
    (hinj : Function.Injective g)
    (hgen : Subgroup.closure (Set.range g) = ⊤) :
    ∀ A : Finset G, A.Nonempty → nbr g A ≠ Finset.univ →
      D + 1 ≤ 2 * ((nbr g A).card - A.card) := by
  intro A₀ hA₀ hA₀u
  let F : Finset (Finset G) :=
    Finset.univ.filter (fun S : Finset G => S.Nonempty ∧ nbr g S ≠ Finset.univ)
  have hA₀F : A₀ ∈ F := by simp [F, hA₀, hA₀u]
  obtain ⟨S₀, hS₀F, hS₀min⟩ :=
    Finset.exists_min_image F (fun S => (nbr g S).card - S.card) ⟨A₀, hA₀F⟩
  let κ : ℕ := (nbr g S₀).card - S₀.card
  have hκ_le : ∀ S ∈ F, κ ≤ (nbr g S).card - S.card := fun S hS => hS₀min S hS
  have hκ_le_A₀ : κ ≤ (nbr g A₀).card - A₀.card := hκ_le A₀ hA₀F
  by_cases hκD : D < κ
  · omega
  push_neg at hκD
  let M : Finset (Finset G) := F.filter (fun S => (nbr g S).card - S.card = κ)
  have hS₀M : S₀ ∈ M := by simp [M, hS₀F, κ]
  obtain ⟨A, hAM, hAmin⟩ := Finset.exists_min_image M Finset.card ⟨S₀, hS₀M⟩
  have hAM' : A ∈ F ∧ (nbr g A).card - A.card = κ := by simpa [M] using hAM
  have hAF : A.Nonempty ∧ nbr g A ≠ Finset.univ := by simpa [F] using hAM'.1
  have hA_ne : A.Nonempty := hAF.1
  have hA_nu : nbr g A ≠ Finset.univ := hAF.2
  have hA_bd : (nbr g A).card - A.card = κ := hAM'.2
  have hA_sub : A.card ≤ (nbr g A).card := card_le_card (subset_nbr g A)
  have hA_nbr_card : (nbr g A).card = A.card + κ := by omega
  let C : Finset G := (nbr g A)ᶜ
  have hC_ne : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply hA_nu
    ext x
    have hx : x ∉ C := by simp [h]
    simpa [C] using hx
  have hC_sub_Ac : nbr g C ⊆ Aᶜ := nbr_compl_subset g hinv A
  have hC_nu : nbr g C ≠ Finset.univ := by
    rcases hA_ne with ⟨x, hx⟩
    intro hEq
    have hx' : x ∈ Aᶜ := hC_sub_Ac (by simp [hEq])
    exact (mem_compl.mp hx') hx
  have hCF : C ∈ F := by simp [F, hC_ne, hC_nu]
  have hC_bd_le : (nbr g C).card - C.card ≤ κ := by
    have h1 : (nbr g C).card ≤ Aᶜ.card := card_le_card hC_sub_Ac
    have h2 : Aᶜ.card = Fintype.card G - A.card := card_compl A
    have h3 : C.card = Fintype.card G - (nbr g A).card := card_compl (nbr g A)
    have h4 : (nbr g A).card ≤ Fintype.card G := card_le_univ (nbr g A)
    omega
  have hC_bd : (nbr g C).card - C.card = κ := le_antisymm hC_bd_le (hκ_le C hCF)
  have hCM : C ∈ M := by simp [M, hCF, hC_bd]
  have hA_le_C : A.card ≤ C.card := hAmin C hCM
  have h2A_le : 2 * A.card + κ ≤ Fintype.card G := by
    have h3 : C.card = Fintype.card G - (nbr g A).card := card_compl (nbr g A)
    have h4 : (nbr g A).card ≤ Fintype.card G := card_le_univ (nbr g A)
    omega
  have hdisj_or_eq : ∀ t : G, Disjoint A (A.image (t * ·)) ∨ A = A.image (t * ·) := by
    intro t
    let B : Finset G := A.image (t * ·)
    have hB_card : B.card = A.card := card_image_of_injective A (mul_right_injective t)
    have hB_nbr : (nbr g B).card = (nbr g A).card := by
      rw [nbr_image_mul_left]
      exact card_image_of_injective (nbr g A) (mul_right_injective t)
    have hB_bd : (nbr g B).card - B.card = κ := by rw [hB_nbr, hB_card, hA_bd]
    by_contra h
    rcases not_or.mp h with ⟨hnotdisj, hneq⟩
    rw [not_disjoint_iff] at hnotdisj
    rcases hnotdisj with ⟨z, hzA, hzB⟩
    have hinter_ne : (A ∩ B).Nonempty := ⟨z, mem_inter.mpr ⟨hzA, hzB⟩⟩
    have hinter_nu : nbr g (A ∩ B) ≠ Finset.univ := by
      intro hEq
      apply hA_nu
      exact subset_antisymm (subset_univ _) (hEq ▸ nbr_mono g inter_subset_left)
    have hinter_F : A ∩ B ∈ F := by simp [F, hinter_ne, hinter_nu]
    have hunion_ne : (A ∪ B).Nonempty := hA_ne.mono subset_union_left
    have hunion_nu : nbr g (A ∪ B) ≠ Finset.univ := by
      intro hEq
      have hstar_sub :
          insert z ((Finset.univ : Finset (Fin D)).image fun i => z * g i) ⊆
            nbr g A ∩ nbr g B :=
        subset_inter (star_subset_nbr g hzA) (star_subset_nbr g hzB)
      have hstar_le : D + 1 ≤ (nbr g A ∩ nbr g B).card := by
        rw [← card_star g hne hinj z]
        exact card_le_card hstar_sub
      have hsum : (nbr g A ∪ nbr g B).card + (nbr g A ∩ nbr g B).card =
          (nbr g A).card + (nbr g B).card := card_union_add_card_inter (nbr g A) (nbr g B)
      have hunion_card : (nbr g A ∪ nbr g B).card = Fintype.card G := by
        rw [← nbr_union, hEq, card_univ]
      omega
    have hunion_F : A ∪ B ∈ F := by simp [F, hunion_ne, hunion_nu]
    have hsubm : ((nbr g (A ∪ B)).card - (A ∪ B).card) +
        ((nbr g (A ∩ B)).card - (A ∩ B).card) ≤ κ + κ := by
      simpa [hA_bd, hB_bd] using boundary_submodular g A B
    have h1 : κ ≤ (nbr g (A ∪ B)).card - (A ∪ B).card := hκ_le (A ∪ B) hunion_F
    have h2 : κ ≤ (nbr g (A ∩ B)).card - (A ∩ B).card := hκ_le (A ∩ B) hinter_F
    have hinter_bd : (nbr g (A ∩ B)).card - (A ∩ B).card = κ := by omega
    have hinter_M : A ∩ B ∈ M := by simp [M, hinter_F, hinter_bd]
    have hA_le_inter : A.card ≤ (A ∩ B).card := hAmin (A ∩ B) hinter_M
    have hinter_eq : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left hA_le_inter
    have hAB : A ⊆ B := by
      intro x hx
      exact (mem_inter.mp (hinter_eq.symm ▸ hx)).2
    exact hneq (eq_of_subset_of_card_le hAB hB_card.le)
  have hA_univ : A ≠ Finset.univ := by
    intro hEq
    apply hA_nu
    exact subset_antisymm (subset_univ _) (hEq ▸ subset_nbr g A)
  have hpos : 0 < (CayleyCut.boundary g A).card :=
    CayleyCut.boundary_card_pos g hinv hgen hA_ne hA_univ
  rcases card_pos.mp hpos with ⟨⟨x, i⟩, hxi⟩
  have hxA : x ∈ A := (mem_product.mp (mem_filter.mp hxi).1).1
  have hxi_out : x * g i ∉ A := (mem_filter.mp hxi).2
  have hshift_sub : A.image (fun a => a * g i) ⊆ nbr g A \ A := by
    intro y hy
    rcases mem_image.mp hy with ⟨a, haA, rfl⟩
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · exact (mem_nbr g A).mpr (Or.inr ⟨a, haA, i, rfl⟩)
    · intro hagi
      let t : G := a * x⁻¹
      have htx : t * x = a := by simp [t, mul_assoc]
      have hnotdisj : ¬ Disjoint A (A.image (t * ·)) := by
        rw [not_disjoint_iff]
        exact ⟨a, haA, mem_image.mpr ⟨x, hxA, htx⟩⟩
      have hAt : A = A.image (t * ·) := (hdisj_or_eq t).resolve_left hnotdisj
      have hmem : a * g i ∈ A.image (t * ·) := hAt ▸ hagi
      rcases mem_image.mp hmem with ⟨w, hwA, htw⟩
      have htw' : t * w = t * (x * g i) := by rw [htw, ← mul_assoc, htx]
      exact hxi_out (mul_left_cancel htw' ▸ hwA)
  have hA_le_κ : A.card ≤ κ := by
    have hcard_img : (A.image (fun a => a * g i)).card = A.card :=
      card_image_of_injective A (mul_left_injective (g i))
    have hcard_sdiff : (nbr g A \ A).card = (nbr g A).card - A.card :=
      card_sdiff (subset_nbr g A)
    have hle : (A.image (fun a => a * g i)).card ≤ (nbr g A \ A).card :=
      card_le_card hshift_sub
    omega
  have hstar_A : D + 1 ≤ (nbr g A).card := by
    rw [← card_star g hne hinj x]
    exact card_le_card (star_subset_nbr g hxA)
  omega

end CayleyVertex

#print axioms CayleyVertex.vertex_bound
