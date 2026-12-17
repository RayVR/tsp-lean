import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
Edge connectivity of a finite Cayley graph of involutions.

This file proves a lower bound for a finite group `G` and an injective map `g : Fin D → G`.
Each generator `g i` is an involution not equal to `1`, and `Set.range g` generates `G`.
Then the edge boundary of each nonempty proper subset of `G` has a minimum of `D` edges.
-/

namespace CayleyCut

open Finset

/-- Edge boundary of `A` for the generators `g`. -/
def boundary {G : Type*} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A : Finset G) : Finset (G × Fin D) :=
  (A ×ˢ Finset.univ).filter (fun z : G × Fin D => z.1 * g z.2 ∉ A)

/-- Edge reversal maps the boundary of `A` to the boundary of `Aᶜ`. -/
theorem boundary_compl {G : Type*} [Group G] [Fintype G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (hg : ∀ i, g i * g i = 1) (A : Finset G) :
    boundary g Aᶜ = (boundary g A).image (fun z : G × Fin D => (z.1 * g z.2, z.2)) := by
  ext w
  simp only [boundary, mem_filter, mem_product, mem_univ, and_true, mem_compl, not_not, mem_image]
  constructor
  · intro hw
    refine ⟨(w.1 * g w.2, w.2), ⟨hw.2, ?_⟩, Prod.ext (by simp [mul_assoc, hg w.2]) rfl⟩
    simpa [mul_assoc, hg w.2] using hw.1
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    refine ⟨hz2, ?_⟩
    simpa [mul_assoc, hg z.2] using hz1

/-- The edge boundary of `Aᶜ` has the same cardinality as the edge boundary of `A`. -/
theorem boundary_card_compl {G : Type*} [Group G] [Fintype G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (hg : ∀ i, g i * g i = 1) (A : Finset G) :
    (boundary g Aᶜ).card = (boundary g A).card := by
  rw [boundary_compl g hg A]
  refine Finset.card_image_of_injective _ ?_
  intro z₁ z₂ hEq
  rcases Prod.mk.inj hEq with ⟨h1, h2⟩
  rw [h2] at h1
  exact Prod.ext (mul_right_cancel h1) h2

/-- Left multiplication of `A` maps the edge boundary by left multiplication. -/
theorem boundary_image_mul_left {G : Type*} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (t : G) (A : Finset G) :
    boundary g (A.image (t * ·)) = (boundary g A).image (fun z : G × Fin D => (t * z.1, z.2)) := by
  ext w
  simp only [boundary, mem_filter, mem_product, mem_univ, and_true, mem_image]
  constructor
  · rintro ⟨⟨x, hxA, htx⟩, hnot⟩
    refine ⟨(x, w.2), ⟨hxA, ?_⟩, Prod.ext htx rfl⟩
    intro hxg
    apply hnot
    exact ⟨x * g w.2, hxg, by rw [← mul_assoc, htx]⟩
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    refine ⟨⟨z.1, hz1, rfl⟩, ?_⟩
    rintro ⟨y, hyA, hty⟩
    have hty' : t * y = t * (z.1 * g z.2) := by simpa [mul_assoc] using hty
    exact hz2 (mul_left_cancel hty' ▸ hyA)

/-- Left multiplication of `A` keeps the cardinality of the edge boundary. -/
theorem boundary_card_image_mul_left {G : Type*} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (t : G) (A : Finset G) :
    (boundary g (A.image (t * ·))).card = (boundary g A).card := by
  rw [boundary_image_mul_left g t A]
  refine Finset.card_image_of_injective _ ?_
  intro z₁ z₂ hEq
  rcases Prod.mk.inj hEq with ⟨h1, h2⟩
  exact Prod.ext (mul_left_cancel h1) h2

private theorem boundary_card_eq_sum_univ {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {D : ℕ} (g : Fin D → G) (A : Finset G) :
    (boundary g A).card =
      ∑ z : G × Fin D, if z.1 ∈ A ∧ z.1 * g z.2 ∉ A then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext z
  simp [boundary]

/-- The cardinality of the edge boundary is submodular. -/
theorem boundary_submodular {G : Type*} [Group G] [Fintype G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A B : Finset G) :
    (boundary g (A ∪ B)).card + (boundary g (A ∩ B)).card ≤
      (boundary g A).card + (boundary g B).card := by
  simp only [boundary_card_eq_sum_univ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro z _
  by_cases h1 : z.1 ∈ A <;> by_cases h2 : z.1 ∈ B <;>
    by_cases h3 : z.1 * g z.2 ∈ A <;> by_cases h4 : z.1 * g z.2 ∈ B <;>
    simp [h1, h2, h3, h4]

/-- The cardinality of the edge boundary is the sum of the external degrees in `A`. -/
theorem boundary_card_eq_sum {G : Type*} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A : Finset G) :
    (boundary g A).card =
      ∑ x ∈ A, (Finset.univ.filter (fun i : Fin D => x * g i ∉ A)).card := by
  simp only [boundary, Finset.card_filter, Finset.sum_product]

/-- Each nonempty proper subset of `G` has a positive edge boundary. -/
theorem boundary_card_pos {G : Type*} [Group G] [Fintype G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (hg : ∀ i, g i * g i = 1)
    (hgen : Subgroup.closure (Set.range g) = ⊤)
    {A : Finset G} (hA : A.Nonempty) (hAu : A ≠ Finset.univ) :
    0 < (boundary g A).card := by
  refine Nat.pos_of_ne_zero ?_
  intro hzero
  have hempty : boundary g A = ∅ := Finset.card_eq_zero.mp hzero
  have hclosed : ∀ x ∈ A, ∀ i : Fin D, x * g i ∈ A := by
    intro x hx i
    by_contra hnot
    have hmem : (x, i) ∈ boundary g A := by
      simp [boundary, hx, hnot]
    simp [hempty] at hmem
  let H : Subgroup G :=
    { carrier := {y : G | ∀ x : G, x ∈ A ↔ x * y ∈ A}
      one_mem' := fun x => by simp
      mul_mem' := fun {y₁ y₂} h₁ h₂ x => by rw [h₁ x, h₂ (x * y₁), mul_assoc]
      inv_mem' := fun {y} hy x => by
        have h := hy (x * y⁻¹)
        simpa [mul_assoc] using h.symm }
  have hrange : Set.range g ⊆ (H : Set G) := by
    rintro y ⟨i, rfl⟩ x
    refine ⟨fun hx => hclosed x hx i, fun hxi => ?_⟩
    simpa [mul_assoc, hg i] using hclosed (x * g i) hxi i
  have htop : (⊤ : Subgroup G) ≤ H := by
    rw [← hgen]
    exact (Subgroup.closure_le H).mpr hrange
  rcases hA with ⟨a, ha⟩
  apply hAu
  ext b
  simp only [mem_univ, iff_true]
  have hmem : a⁻¹ * b ∈ H := htop (Subgroup.mem_top (a⁻¹ * b))
  have hab : a ∈ A ↔ a * (a⁻¹ * b) ∈ A := hmem a
  simpa [mul_assoc] using hab.mp ha

/-- Each nonempty proper subset of `G` has a minimum of `D` edges in its boundary. -/
theorem degree_le_boundary {G : Type*} [Group G] [Fintype G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G)
    (hg : ∀ i, g i * g i = 1)
    (hne : ∀ i, g i ≠ 1)
    (hinj : Function.Injective g)
    (hgen : Subgroup.closure (Set.range g) = ⊤)
    (A : Finset G) (hA : A.Nonempty) (hAu : A ≠ Finset.univ) :
    D ≤ ((A ×ˢ Finset.univ).filter (fun z : G × Fin D => z.1 * g z.2 ∉ A)).card := by
  change D ≤ (boundary g A).card
  let F : Finset (Finset G) := Finset.univ.filter (fun S : Finset G => S.Nonempty ∧ S ≠ Finset.univ)
  have hAF : A ∈ F := by simp [F, hA, hAu]
  obtain ⟨S₀, hS₀F, hS₀min⟩ := Finset.exists_min_image F (fun S => (boundary g S).card) ⟨A, hAF⟩
  let m : ℕ := (boundary g S₀).card
  have hm_le : ∀ S ∈ F, m ≤ (boundary g S).card := fun S hS => hS₀min S hS
  let M : Finset (Finset G) := F.filter (fun S => (boundary g S).card = m)
  have hS₀M : S₀ ∈ M := by simp [M, hS₀F, m]
  obtain ⟨K, hKM, hKmin⟩ := Finset.exists_min_image M Finset.card ⟨S₀, hS₀M⟩
  have hKM' : K ∈ F ∧ (boundary g K).card = m := by simpa [M] using hKM
  have hK_ne : K.Nonempty := (by simpa [F] using hKM'.1 : K.Nonempty ∧ K ≠ Finset.univ).1
  have hK_univ : K ≠ Finset.univ := (by simpa [F] using hKM'.1 : K.Nonempty ∧ K ≠ Finset.univ).2
  have hK_bd : (boundary g K).card = m := hKM'.2
  have hKc_ne : Kᶜ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hK_univ
    ext x
    have hx : x ∉ Kᶜ := by simp [h]
    simpa using hx
  have hKc_univ : Kᶜ ≠ Finset.univ := by
    rcases hK_ne with ⟨x, hx⟩
    intro h
    have hx' : x ∈ Kᶜ := by simp [h]
    exact (mem_compl.mp hx') hx
  have hKc_M : Kᶜ ∈ M := by
    simp [M, F, hKc_ne, hKc_univ, boundary_card_compl g hg K, hK_bd]
  have hK_le_Kc : K.card ≤ Kᶜ.card := hKmin Kᶜ hKc_M
  have h2K : 2 * K.card ≤ Fintype.card G := by
    have hcompl : Kᶜ.card = Fintype.card G - K.card := Finset.card_compl K
    have hK_le_G : K.card ≤ Fintype.card G := Finset.card_le_univ K
    omega
  have hdisj_or_eq : ∀ t : G, Disjoint K (K.image (t * ·)) ∨ K = K.image (t * ·) := by
    intro t
    let K' : Finset G := K.image (t * ·)
    have hK'_card : K'.card = K.card :=
      Finset.card_image_of_injective K (mul_right_injective t)
    have hK'_bd : (boundary g K').card = m := by
      rw [boundary_card_image_mul_left, hK_bd]
    by_contra h
    rcases not_or.mp h with ⟨hnotdisj, hneq⟩
    have hinter_ne : (K ∩ K').Nonempty := by
      rw [Finset.not_disjoint_iff] at hnotdisj
      rcases hnotdisj with ⟨x, hxK, hxK'⟩
      exact ⟨x, mem_inter.mpr ⟨hxK, hxK'⟩⟩
    have hinter_lt : (K ∩ K').card < K.card := by
      refine lt_of_le_of_ne (Finset.card_le_card inter_subset_left) ?_
      intro heq
      have hsub : K ∩ K' = K := Finset.eq_of_subset_of_card_le inter_subset_left heq.ge
      have hKK' : K ⊆ K' := by
        intro x hx
        exact (mem_inter.mp (hsub.symm ▸ hx)).2
      exact hneq (Finset.eq_of_subset_of_card_le hKK' hK'_card.le)
    have hinter_univ : K ∩ K' ≠ Finset.univ := by
      intro hEq
      have hle : K.card ≤ Fintype.card G := Finset.card_le_univ K
      have hcard : (K ∩ K').card = Fintype.card G := by simp [hEq]
      omega
    have hinter_F : K ∩ K' ∈ F := by simp [F, hinter_ne, hinter_univ]
    have hunion_ne : (K ∪ K').Nonempty := hK_ne.mono subset_union_left
    have hunion_univ : K ∪ K' ≠ Finset.univ := by
      intro hEq
      have hsum : (K ∪ K').card + (K ∩ K').card = K.card + K'.card :=
        Finset.card_union_add_card_inter K K'
      have hpos : 0 < (K ∩ K').card := hinter_ne.card_pos
      have hcard : (K ∪ K').card = Fintype.card G := by simp [hEq]
      omega
    have hunion_F : K ∪ K' ∈ F := by simp [F, hunion_ne, hunion_univ]
    have h1 : m ≤ (boundary g (K ∪ K')).card := hm_le (K ∪ K') hunion_F
    have h2 : m ≤ (boundary g (K ∩ K')).card := hm_le (K ∩ K') hinter_F
    have hsubm : (boundary g (K ∪ K')).card + (boundary g (K ∩ K')).card ≤ m + m := by
      simpa [hK_bd, hK'_bd] using boundary_submodular g K K'
    have hinter_bd : (boundary g (K ∩ K')).card = m := by omega
    have hinter_M : K ∩ K' ∈ M := by simp [M, hinter_F, hinter_bd]
    have hge : K.card ≤ (K ∩ K').card := hKmin (K ∩ K') hinter_M
    omega
  rcases hK_ne with ⟨x₀, hx₀⟩
  have hout_eq :
      ∀ x ∈ K,
        Finset.univ.filter (fun i : Fin D => x * g i ∉ K) =
          Finset.univ.filter (fun i : Fin D => x₀ * g i ∉ K) := by
    intro x hx
    let t : G := x * x₀⁻¹
    have htx₀ : t * x₀ = x := by simp [t, mul_assoc]
    have hnotdisj : ¬ Disjoint K (K.image (t * ·)) := by
      rw [Finset.not_disjoint_iff]
      exact ⟨x, hx, mem_image.mpr ⟨x₀, hx₀, htx₀⟩⟩
    have hKt : K = K.image (t * ·) := (hdisj_or_eq t).resolve_left hnotdisj
    ext i
    simp only [mem_filter, mem_univ, true_and, not_iff_not]
    constructor
    · intro hxi
      have hmem : t * (x₀ * g i) ∈ K.image (t * ·) := by
        rw [← hKt, ← mul_assoc, htx₀]
        exact hxi
      rcases mem_image.mp hmem with ⟨y, hyK, hty⟩
      exact (mul_left_cancel hty) ▸ hyK
    · intro hx₀i
      rw [hKt]
      refine mem_image.mpr ⟨x₀ * g i, hx₀i, ?_⟩
      rw [← mul_assoc, htx₀]
  let h : ℕ := (Finset.univ.filter (fun i : Fin D => x₀ * g i ∉ K)).card
  have hm_eq : m = K.card * h := by
    calc
      m = (boundary g K).card := hK_bd.symm
      _ = ∑ x ∈ K, (Finset.univ.filter (fun i : Fin D => x * g i ∉ K)).card :=
        boundary_card_eq_sum g K
      _ = ∑ _x ∈ K, h := Finset.sum_congr rfl (fun x hx => by simp [h, hout_eq x hx])
      _ = K.card * h := by simp
  have hm_pos : 0 < m := by
    rw [← hK_bd]
    exact boundary_card_pos g hg hgen ⟨x₀, hx₀⟩ hK_univ
  have hK_pos : 1 ≤ K.card := Finset.Nonempty.card_pos ⟨x₀, hx₀⟩
  have hh_pos : 1 ≤ h := by
    refine Nat.pos_of_ne_zero ?_
    intro hh0
    rw [hh0, Nat.mul_zero] at hm_eq
    omega
  let I : Finset (Fin D) := Finset.univ.filter (fun i : Fin D => x₀ * g i ∈ K)
  have hIh : I.card + h = D := by
    have hsum := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin D))) (p := fun i : Fin D => x₀ * g i ∈ K)
    simpa [I, h] using hsum
  let img : Finset G := I.image (fun i : Fin D => x₀ * g i)
  have himg_card : img.card = I.card :=
    Finset.card_image_of_injective I ((mul_right_injective x₀).comp hinj)
  have hx₀_not_img : x₀ ∉ img := by
    intro hmem
    rcases mem_image.mp hmem with ⟨i, _, hi⟩
    have hi' : x₀ * g i = x₀ * 1 := by simpa using hi
    exact hne i (mul_left_cancel hi')
  have hsub_K : insert x₀ img ⊆ K := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hyimg
    · exact hx₀
    · rcases mem_image.mp hyimg with ⟨i, hi, rfl⟩
      exact (mem_filter.mp hi).2
  have hI_le : I.card + 1 ≤ K.card := by
    have hcard : (insert x₀ img).card ≤ K.card := Finset.card_le_card hsub_K
    rw [Finset.card_insert_of_not_mem hx₀_not_img, himg_card] at hcard
    exact hcard
  have hmul : K.card + h ≤ K.card * h + 1 := by
    cases hK' : K.card with
    | zero => omega
    | succ a =>
      cases hh' : h with
      | zero => omega
      | succ b =>
        simp only [Nat.succ_mul, Nat.mul_succ]
        omega
  have hm_le_A : m ≤ (boundary g A).card := hm_le A hAF
  omega

end CayleyCut

#print axioms CayleyCut.degree_le_boundary
