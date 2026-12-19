import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Edge coloring of a regular bipartite multigraph

Each n-regular bipartite multigraph has an edge coloring with n colors.
Each step of the induction uses Hall's theorem to remove one perfect matching.
-/

namespace CutParityLaw

open Finset

noncomputable section

private theorem filter_mem_card {A E : Type} [Fintype A] [Fintype E] [DecidableEq A]
    (f : E → A) (n : ℕ) (hf : ∀ a, (univ.filter fun e => f e = a).card = n) (S : Finset A) :
    (univ.filter fun e => f e ∈ S).card = S.card * n := by
  calc
    (univ.filter fun e => f e ∈ S).card
        = ∑ e : E, if f e ∈ S then 1 else 0 := card_filter _ _
    _ = ∑ e : E, ∑ a ∈ S, if f e = a then 1 else 0 := by
          apply sum_congr rfl
          intro e _
          simp [sum_ite_eq']
    _ = ∑ a ∈ S, ∑ e : E, if f e = a then 1 else 0 := sum_comm
    _ = ∑ a ∈ S, (univ.filter fun e => f e = a).card := by
          apply sum_congr rfl
          intro a _
          rw [card_filter]
    _ = ∑ _a ∈ S, n := sum_congr rfl fun a _ => hf a
    _ = S.card * n := by simp

private theorem exists_matching {L R E : Type} [Fintype L] [Fintype R] [Fintype E]
    [DecidableEq L] [DecidableEq R] [DecidableEq E]
    {n : ℕ} (hn : 0 < n) (l : E → L) (r : E → R)
    (hl : ∀ i, (univ.filter fun e => l e = i).card = n)
    (hr : ∀ j, (univ.filter fun e => r e = j).card = n) :
    ∃ M : Finset E,
      (∀ i, ∃! e, l e = i ∧ e ∈ M) ∧
      (∀ j, ∃! e, r e = j ∧ e ∈ M) := by
  let N : L → Finset R := fun i => (univ.filter fun e => l e = i).image r
  have hall (S : Finset L) : S.card ≤ (S.biUnion N).card := by
    let T := S.biUnion N
    have hsub : (univ.filter fun e => l e ∈ S) ⊆ univ.filter fun e => r e ∈ T := by
      intro e he
      have hle : l e ∈ S := (mem_filter.mp he).2
      refine mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨l e, hle, ?_⟩⟩
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    have hle : S.card * n ≤ T.card * n := by
      rw [← filter_mem_card l n hl S, ← filter_mem_card r n hr T]
      exact card_le_card hsub
    exact Nat.le_of_mul_le_mul_right hle hn
  obtain ⟨g, hgInj, hgMem⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have hcardLR : Fintype.card L = Fintype.card R := by
    have hL := filter_mem_card l n hl univ
    have hR := filter_mem_card r n hr univ
    simp only [mem_univ, filter_True, card_univ] at hL hR
    exact Nat.eq_of_mul_eq_mul_right hn (hL.symm.trans hR)
  have hgBij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hgInj, hcardLR⟩
  have hedge (i : L) : ∃ e : E, l e = i ∧ r e = g i := by
    obtain ⟨e, he, hre⟩ := mem_image.mp (hgMem i)
    exact ⟨e, (mem_filter.mp he).2, hre⟩
  let pick : L → E := fun i => Classical.choose (hedge i)
  have hpickL (i : L) : l (pick i) = i := (Classical.choose_spec (hedge i)).1
  have hpickR (i : L) : r (pick i) = g i := (Classical.choose_spec (hedge i)).2
  refine ⟨univ.image pick, ?_, ?_⟩
  · intro i
    refine ⟨pick i, ⟨hpickL i, mem_image_of_mem pick (mem_univ i)⟩, ?_⟩
    rintro e ⟨heL, heM⟩
    obtain ⟨i', _, rfl⟩ := mem_image.mp heM
    rw [hpickL i'] at heL
    rw [heL]
  · intro j
    obtain ⟨i, rfl⟩ := hgBij.2 j
    refine ⟨pick i, ⟨hpickR i, mem_image_of_mem pick (mem_univ i)⟩, ?_⟩
    rintro e ⟨heR, heM⟩
    obtain ⟨i', _, rfl⟩ := mem_image.mp heM
    rw [hpickR i'] at heR
    rw [hgInj heR]

private theorem card_subtype_filter {A E : Type} [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : E → A) (M : Finset E) {n : ℕ} {a : A}
    (hcard : (univ.filter fun e => f e = a).card = n + 1)
    (huniq : ∃! e, f e = a ∧ e ∈ M) :
    (univ.filter fun e : { e : E // e ∉ M } => f e.1 = a).card = n := by
  obtain ⟨e₀, ⟨he₀f, he₀M⟩, he₀u⟩ := huniq
  have hbij :
      (univ.filter fun e : { e : E // e ∉ M } => f e.1 = a).card =
        ((univ.filter fun e : E => f e = a).erase e₀).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      have hfe : f e.1 = a := (mem_filter.mp he).2
      have hne : e.1 ≠ e₀ := fun h => e.2 (h ▸ he₀M)
      exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hfe⟩⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro e he
      obtain ⟨hne, hfe⟩ := mem_erase.mp he
      have hfa : f e = a := (mem_filter.mp hfe).2
      have hnotM : e ∉ M := fun hM => hne (he₀u e ⟨hfa, hM⟩)
      exact ⟨⟨e, hnotM⟩, mem_filter.mpr ⟨mem_univ _, hfa⟩, rfl⟩
  have he₀mem : e₀ ∈ univ.filter fun e => f e = a :=
    mem_filter.mpr ⟨mem_univ e₀, he₀f⟩
  rw [hbij, card_erase_of_mem he₀mem, hcard]
  omega

private theorem extend_unique {A E : Type} [DecidableEq E] {n : ℕ}
    (f : E → A) (M : Finset E) (c' : { e : E // e ∉ M } → Fin n)
    (hM : ∀ a, ∃! e, f e = a ∧ e ∈ M)
    (hc' : ∀ a k, ∃! e : { e : E // e ∉ M }, f e.1 = a ∧ c' e = k)
    (a : A) (k : Fin (n + 1)) :
    ∃! e, f e = a ∧ (if h : e ∈ M then (0 : Fin (n + 1)) else (c' ⟨e, h⟩).succ) = k := by
  refine Fin.cases ?_ ?_ k
  · obtain ⟨e₀, ⟨he₀f, he₀M⟩, he₀u⟩ := hM a
    refine ⟨e₀, ⟨he₀f, by simp [he₀M]⟩, ?_⟩
    rintro e ⟨hfe, hce⟩
    by_cases heM : e ∈ M
    · exact he₀u e ⟨hfe, heM⟩
    · simp only [dif_neg heM] at hce
      exact (Fin.succ_ne_zero _ hce).elim
  · intro k'
    obtain ⟨e₀, ⟨he₀f, he₀c⟩, he₀u⟩ := hc' a k'
    refine ⟨e₀.1, ⟨he₀f, by simp [e₀.2, he₀c]⟩, ?_⟩
    rintro e ⟨hfe, hce⟩
    by_cases heM : e ∈ M
    · simp only [dif_pos heM] at hce
      exact (Fin.succ_ne_zero _ hce.symm).elim
    · simp only [dif_neg heM, Fin.succ_inj] at hce
      exact congrArg Subtype.val (he₀u ⟨e, heM⟩ ⟨hfe, hce⟩)

/-- Each n-regular bipartite multigraph has an edge coloring with one edge of
each color at each vertex. -/
theorem regular_coloring {L R E : Type} [Fintype L] [Fintype R] [Fintype E]
    [DecidableEq L] [DecidableEq R]
    (n : ℕ) (l : E → L) (r : E → R)
    (hl : ∀ i, (univ.filter fun e => l e = i).card = n)
    (hr : ∀ j, (univ.filter fun e => r e = j).card = n) :
    ∃ c : E → Fin n,
      (∀ i k, ∃! e, l e = i ∧ c e = k) ∧
      (∀ j k, ∃! e, r e = j ∧ c e = k) := by
  induction n generalizing E with
  | zero =>
    have hempty (e : E) : False := by
      have hpos : 0 < (univ.filter fun e' => l e' = l e).card :=
        card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      rw [hl (l e)] at hpos
      omega
    exact ⟨fun e => (hempty e).elim, fun _ k => Fin.elim0 k, fun _ k => Fin.elim0 k⟩
  | succ n ih =>
    classical
    obtain ⟨M, hML, hMR⟩ := exists_matching (Nat.succ_pos n) l r hl hr
    let E' := { e : E // e ∉ M }
    let l' : E' → L := fun e => l e.1
    let r' : E' → R := fun e => r e.1
    have hl' (i : L) : (univ.filter fun e : E' => l' e = i).card = n :=
      card_subtype_filter l M (hl i) (hML i)
    have hr' (j : R) : (univ.filter fun e : E' => r' e = j).card = n :=
      card_subtype_filter r M (hr j) (hMR j)
    obtain ⟨c', hc'L, hc'R⟩ := ih l' r' hl' hr'
    refine ⟨fun e => if h : e ∈ M then 0 else (c' ⟨e, h⟩).succ, ?_, ?_⟩
    · intro i k
      exact extend_unique l M c' hML hc'L i k
    · intro j k
      exact extend_unique r M c' hMR hc'R j k

#print axioms regular_coloring

end

end CutParityLaw
