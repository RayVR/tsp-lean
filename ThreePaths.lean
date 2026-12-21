import RetargetPath
import FourComplements

/-!
# Three disjoint parity paths to a common vertex

An edge set connects three vertices. A subset connects the first two vertices.
Three disjoint edge sets join the vertices to a common vertex.
The first two sets use only edges of the specified subset.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq V] [Fintype E] in
private lemma retarget_sub (X : Finset E) (a b : V)
    (hconn : ∀ f : V → Bool, (∀ e ∈ X, f (g e).1 = f (g e).2) → f a = f b) :
    ∃ S : Finset E, S ⊆ X ∧
      ∀ f : V → ZMod 2, (∑ e ∈ S, (f (g e).1 + f (g e).2)) = f a + f b := by
  obtain ⟨S', hS'⟩ := retarget_path (fun e : X => g e.1) a b fun f hf =>
    hconn f fun e he => hf ⟨e, he⟩
  refine ⟨S'.image Subtype.val, ?_, fun f => ?_⟩
  · intro e he
    obtain ⟨⟨e', he'⟩, _, rfl⟩ := mem_image.mp he
    exact he'
  · rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
    exact hS' f

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma conn_of_boundary {S : Finset E} {a b : V}
    (hS : ∀ f : V → ZMod 2, (∑ e ∈ S, (f (g e).1 + f (g e).2)) = f a + f b) :
    ∀ f : V → Bool, (∀ e ∈ S, f (g e).1 = f (g e).2) → f a = f b := by
  intro f hf
  let f₂ : V → ZMod 2 := fun v => if f v then 1 else 0
  have hzero : f₂ a + f₂ b = 0 := by
    rw [← hS f₂]
    refine sum_eq_zero fun e he => ?_
    have hEq : f₂ (g e).1 = f₂ (g e).2 := by simp [f₂, hf e he]
    rw [hEq, zmod_two_double]
  cases ha : f a <;> cases hb : f b
  · rfl
  · simp [f₂, ha, hb] at hzero
  · simp [f₂, ha, hb] at hzero
  · rfl

/-- Find a common vertex and three disjoint subsets of `D` with parity boundaries `x i` and `m`. -/
theorem three_paths (D Q : Finset E) (x : Fin 3 → V)
    (hq : Q ⊆ D)
    (hq01 : ∀ f : V → Bool, (∀ e ∈ Q, f (g e).1 = f (g e).2) → f (x 0) = f (x 1))
    (hc : ∀ f : V → Bool, (∀ e ∈ D, f (g e).1 = f (g e).2) → ∀ i j, f (x i) = f (x j)) :
    ∃ m : V, ∃ P : Fin 3 → Finset E, (∀ i, P i ⊆ D) ∧
      (∀ j, j = 0 ∨ j = 1 → P j ⊆ Q) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i, ∀ f : V → ZMod 2, (∑ e ∈ P i, (f (g e).1 + f (g e).2)) = f (x i) + f m) := by
  obtain ⟨S, hSQ, hS⟩ := retarget_sub (g := g) Q (x 0) (x 1) hq01
  have hSD := hSQ.trans hq
  let C : Finset V := (clusters g S univ).part (x 0)
  have hCpart : C ∈ (clusters g S univ).parts :=
    ((clusters g S univ).part_mem).mpr (mem_univ _)
  obtain ⟨_, _, hJoinC, hDisjC⟩ := mem_clusters.mp hCpart
  have hx0C : x 0 ∈ C := (clusters g S univ).mem_part (mem_univ _)
  have hx1C : x 1 ∈ C := mem_part.mpr ⟨mem_univ _, mem_univ _, fun f hf =>
    conn_of_boundary hS f fun e he => hf e (mem_inter.mpr ⟨he, by simp⟩)⟩
  let S₀ : Finset E := S ∩ inside g C
  have hS₀S : S₀ ⊆ S := inter_subset_left
  have hS₀D : S₀ ⊆ D := hS₀S.trans hSD
  have hSclosed : ∀ e ∈ S, (g e).1 ∈ C ↔ (g e).2 ∈ C := by
    intro e he
    by_contra hne
    exact disjoint_left.mp hDisjC he (mem_across.mpr ⟨mem_univ _, mem_univ _, hne⟩)
  have hS₀ : ∀ f : V → ZMod 2, (∑ e ∈ S₀, (f (g e).1 + f (g e).2)) = f (x 0) + f (x 1) := by
    intro f
    let fC : V → ZMod 2 := fun v => if v ∈ C then f v else 0
    have hsum : (∑ e ∈ S₀, (f (g e).1 + f (g e).2)) =
        ∑ e ∈ S, (fC (g e).1 + fC (g e).2) := by
      rw [← sum_subset hS₀S]
      · refine sum_congr rfl fun e he => ?_
        obtain ⟨h1, h2⟩ := mem_inside.mp (mem_inter.mp he).2
        simp [fC, h1, h2]
      · intro e heS heS₀
        have h1 : (g e).1 ∉ C := fun h1 =>
          heS₀ (mem_inter.mpr ⟨heS, mem_inside.mpr ⟨h1, (hSclosed e heS).mp h1⟩⟩)
        have h2 : (g e).2 ∉ C := fun h2 => h1 ((hSclosed e heS).mpr h2)
        simp [fC, h1, h2]
    rw [hsum, hS fC]
    simp [fC, hx0C, hx1C]
  let K : Finset V := (clusters g (D \ S₀) univ).part (x 2)
  have hKpart : K ∈ (clusters g (D \ S₀) univ).parts :=
    ((clusters g (D \ S₀) univ).part_mem).mpr (mem_univ _)
  obtain ⟨_, _, _, hDisjK⟩ := mem_clusters.mp hKpart
  have hx2K : x 2 ∈ K := (clusters g (D \ S₀) univ).mem_part (mem_univ _)
  have hm_ex : ∃ m : V, m ∈ K ∧ m ∈ C := by
    by_contra hnone
    push_neg at hnone
    let fK : V → Bool := fun v => decide (v ∈ K)
    have hfK : ∀ e ∈ D, fK (g e).1 = fK (g e).2 := by
      intro e heD
      by_cases heS₀ : e ∈ S₀
      · obtain ⟨h1C, h2C⟩ := mem_inside.mp (mem_inter.mp heS₀).2
        have h1K : (g e).1 ∉ K := fun h => hnone _ h h1C
        have h2K : (g e).2 ∉ K := fun h => hnone _ h h2C
        simp [fK, h1K, h2K]
      · have heRest : e ∈ D \ S₀ := mem_sdiff.mpr ⟨heD, heS₀⟩
        have hiff : (g e).1 ∈ K ↔ (g e).2 ∈ K := by
          by_contra hne
          exact disjoint_left.mp hDisjK heRest (mem_across.mpr ⟨mem_univ _, mem_univ _, hne⟩)
        simp [fK, hiff]
    have heq := hc fK hfK 2 0
    have hx0K : x 0 ∉ K := fun h => hnone _ h hx0C
    simp [fK, hx2K, hx0K] at heq
  obtain ⟨m, hmK, hmC⟩ := hm_ex
  obtain ⟨P₀, hP₀S₀, hP₀⟩ := retarget_sub (g := g) S₀ (x 0) m (hJoinC (x 0) hx0C m hmC)
  let P₁ : Finset E := S₀ \ P₀
  have hP₁ : ∀ f : V → ZMod 2, (∑ e ∈ P₁, (f (g e).1 + f (g e).2)) = f (x 1) + f m := by
    intro f
    have hsplit : (∑ e ∈ P₁, (f (g e).1 + f (g e).2)) + (f (x 0) + f m) = f (x 0) + f (x 1) := by
      rw [← hP₀ f, ← hS₀ f]
      exact sum_sdiff hP₀S₀
    calc
      (∑ e ∈ P₁, (f (g e).1 + f (g e).2))
          = (∑ e ∈ P₁, (f (g e).1 + f (g e).2)) + (f (x 0) + f m) + (f (x 0) + f m) := by
              rw [add_assoc, zmod_two_double, add_zero]
      _ = (f (x 0) + f (x 1)) + (f (x 0) + f m) := by rw [hsplit]
      _ = (f (x 0) + f (x 0)) + (f (x 1) + f m) := by ac_rfl
      _ = f (x 1) + f m := by rw [zmod_two_double, zero_add]
  have hm_rel : (paths g (D \ S₀) univ).r (x 2) m := (mem_part.mp hmK).2.2
  obtain ⟨P₂, hP₂Rest, hP₂⟩ := retarget_sub (g := g) (D \ S₀) (x 2) m fun f hf =>
    hm_rel f fun e he => hf e (mem_inter.mp he).1
  have h01 : Disjoint P₀ P₁ := disjoint_sdiff_self_right
  have h02 : Disjoint P₀ P₂ := disjoint_sdiff_self_right.mono hP₀S₀ hP₂Rest
  have h12 : Disjoint P₁ P₂ := disjoint_sdiff_self_right.mono sdiff_subset hP₂Rest
  let P : Fin 3 → Finset E := fun i =>
    match i with
    | ⟨0, _⟩ => P₀
    | ⟨1, _⟩ => P₁
    | ⟨2, _⟩ => P₂
  refine ⟨m, P, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hP₀S₀.trans hS₀D
    · exact sdiff_subset.trans hS₀D
    · exact hP₂Rest.trans sdiff_subset
  · rintro j (rfl | rfl)
    · exact hP₀S₀.trans (hS₀S.trans hSQ)
    · exact sdiff_subset.trans (hS₀S.trans hSQ)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [P, h01, h01.symm, h02, h02.symm, h12, h12.symm]
  · intro i f
    fin_cases i
    · exact hP₀ f
    · exact hP₁ f
    · exact hP₂ f

end RailBridge.Uniform

#print axioms RailBridge.Uniform.three_paths

/-!
## Three disjoint arm paths from a vertex

Three edges connect a vertex `o` to three other vertices.
An edge set `D` has no edge in `border g {o}` and connects those three vertices.
Then there is a vertex `m` and three disjoint edge sets.
Each set has only one edge in `border g {o}` and has parity boundary `o` and `m`.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Give a vertex `m` and three disjoint subsets of `univ.image a ∪ D` with parity boundary `o` and `m`. -/
theorem arm_paths (o : V) (a : Fin 3 → E) (x : Fin 3 → V) (D Q : Finset E)
    (hq : Q ⊆ D)
    (hq01 : ∀ f : V → Bool, (∀ e ∈ Q, f (g e).1 = f (g e).2) → f (x 0) = f (x 1))
    (ha : Function.Injective a)
    (hg : ∀ j, g (a j) = (o, x j) ∨ g (a j) = (x j, o))
    (hn : ∀ j, x j ≠ o)
    (hd : D ∩ border g {o} = ∅)
    (hc : ∀ f : V → Bool, (∀ e ∈ D, f (g e).1 = f (g e).2) → ∀ i j, f (x i) = f (x j)) :
    ∃ m : V, ∃ L : Fin 3 → Finset E, (univ.biUnion L ⊆ univ.image a ∪ D) ∧
      (∀ j, j = 0 ∨ j = 1 → L j ⊆ univ.image a ∪ Q) ∧
      (∀ j, L j ∩ border g {o} = {a j}) ∧
      (∀ j k, j ≠ k → Disjoint (L j) (L k)) ∧
      (∀ j, ∀ f : V → ZMod 2, (∑ e ∈ L j, (f (g e).1 + f (g e).2)) = f o + f m) := by
  obtain ⟨m, P, hPD, hPQ, hPdisj, hPsum⟩ := three_paths (g := g) D Q x hq hq01 hc
  have hab : ∀ j, a j ∈ border g {o} := fun j => by
    rcases hg j with h | h <;> simp [mem_border, h, hn j]
  have haD : ∀ j, a j ∉ D := fun j hmem => by
    have : a j ∈ D ∩ border g {o} := mem_inter.mpr ⟨hmem, hab j⟩
    simp [hd] at this
  let L : Fin 3 → Finset E := fun j => insert (a j) (P j)
  refine ⟨m, L, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
    rcases mem_insert.mp hj with rfl | heP
    · exact mem_union_left _ (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
    · exact mem_union_right _ (hPD j heP)
  · intro j hj e he
    rcases mem_insert.mp he with rfl | heP
    · exact mem_union_left _ (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
    · exact mem_union_right _ (hPQ j hj heP)
  · intro j
    ext e
    simp only [L, mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | heP, heb⟩
      · rfl
      · exfalso
        have : e ∈ D ∩ border g {o} := mem_inter.mpr ⟨hPD j heP, heb⟩
        simp [hd] at this
    · rintro rfl
      exact ⟨Or.inl rfl, hab j⟩
  · intro j k hjk
    have hajk : a j ≠ a k := fun h => hjk (ha h)
    have hajPk : a j ∉ P k := fun h => haD j (hPD k h)
    have hakPj : a k ∉ P j := fun h => haD k (hPD j h)
    exact disjoint_insert_left.mpr
      ⟨by simp [L, hajk, hajPk], disjoint_insert_right.mpr ⟨hakPj, hPdisj j k hjk⟩⟩
  · intro j f
    have hajPj : a j ∉ P j := fun h => haD j (hPD j h)
    have ha_sum : f (g (a j)).1 + f (g (a j)).2 = f o + f (x j) := by
      rcases hg j with h | h
      · simp [h]
      · simp [h, add_comm]
    calc
      (∑ e ∈ L j, (f (g e).1 + f (g e).2))
          = (f (g (a j)).1 + f (g (a j)).2) + ∑ e ∈ P j, (f (g e).1 + f (g e).2) :=
            sum_insert hajPj
      _ = (f o + f (x j)) + (f (x j) + f m) := by rw [ha_sum, hPsum j f]
      _ = f o + (f (x j) + f (x j)) + f m := by ac_rfl
      _ = f o + f m := by rw [zmod_two_double, add_zero]

end RailBridge.Uniform

#print axioms RailBridge.Uniform.arm_paths
