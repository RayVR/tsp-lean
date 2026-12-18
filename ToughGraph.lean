import TripleDual

/-!
# The graph on 42 vertices of Bauer, Broersma and Veldman

Use five blocks of eight positions on the outer cycles.
Positions zero and four are the two ports in each block.
Positions two and six have degree four after the join.
Vertices 40 and 41 are universal.

The lower bound on total weight on nonedges is `14 / 3`.
-/

namespace ToughGraph
open Finset FractionalCuts HalfCuts CutObjectives
noncomputable section

abbrev City := Fin 42

/-- The outer cycle and the square on its odd positions give twelve edges in each block. -/
def adjacent (i j : City) : Prop :=
  i ≠ j ∧
    (40 ≤ i.val ∨ 40 ≤ j.val ∨
      (i.val % 4 = 0 ∧ j.val % 4 = 0) ∨
      (i.val / 8 = j.val / 8 ∧
        ((i.val + 1) % 8 = j.val % 8 ∨ (j.val + 1) % 8 = i.val % 8 ∨
        (i.val % 2 = 1 ∧ j.val % 2 = 1 ∧
          ((i.val + 2) % 8 = j.val % 8 ∨ (j.val + 2) % 8 = i.val % 8)))))

instance (i j : City) : Decidable (adjacent i j) := by unfold adjacent; infer_instance

/-- One unit for each nonedge. -/
def missing (i j : City) : ℕ := if adjacent i j then 0 else 1

theorem missing_symm (i j : City) : missing i j = missing j i := by
  have he : adjacent i j ↔ adjacent j i := by
    unfold adjacent
    rw [ne_comm,eq_comm (a := i.val / 8) (b := j.val / 8)]
    tauto
  simp only [missing,he]

private def price (i : City) : ℕ :=
  if 40 ≤ i.val then 0 else if i.val % 4 = 2 then 2 else 1

private def pocket (r : Fin 10) : Finset City :=
  univ.filter fun i => i.val / 4 = r.val ∧ i.val % 4 ≠ 0

private theorem price_le (i : City) : price i ≤ 2 := by
  unfold price
  split_ifs <;> omega

private theorem neighbors (a b : City) (ha : price a = 2) (hb : 0 < price b)
    (hab : missing a b = 0) :
    price b = 1 ∧ a.val / 4 = b.val / 4 ∧ b.val % 4 ≠ 0 := by
  have he : adjacent a b := by simpa [missing] using hab
  unfold price at ha hb ⊢
  unfold adjacent at he
  split_ifs at ha hb ⊢ <;> omega

private theorem common (a b c : City) (hab : a ≠ b)
    (ha : price a = 2) (hb : price b = 2) (hc : 0 < price c)
    (hac : missing a c = 0) (hbc : missing b c = 0) : False := by
  have h₁ := (neighbors a c ha hc hac).2.1
  have h₂ := (neighbors b c hb hc hbc).2.1
  have hj {i : City} (h : price i = 2) : i.val % 4 = 2 := by
    unfold price at h
    split_ifs at h <;> omega
  have h₃ := hj ha
  have h₄ := hj hb
  exact hab (Fin.ext (by omega))

private theorem overage (a b c : City) (hab : a ≠ b) (hac : a ≠ c) (ha : price a = 2)
    (h : 3 + missing a b + missing a c + missing b c < price a + price b + price c) :
    price a + price b + price c = 4 ∧ ∃ r, a ∈ pocket r ∧ b ∈ pocket r ∧ c ∈ pocket r := by
  have hb := price_le b
  have hc := price_le c
  have hb₂ : price b ≠ 2 := by
    intro he
    have hn : missing a b ≠ 0 := fun e => by
      have := (neighbors a b ha (by omega) e).1
      omega
    have := common a b c hab ha he
    have h₁ := neighbors a c ha
    have h₂ := neighbors b c he
    by_cases hp : price c = 2
    · have hm : missing a c ≠ 0 := fun e => by have := (h₁ (by omega) e).1; omega
      have hn' : missing b c ≠ 0 := fun e => by have := (h₂ (by omega) e).1; omega
      omega
    exact this (by omega) (by omega) (by omega)
  have hc₂ : price c ≠ 2 := by
    intro he
    have hn : missing a c ≠ 0 := fun e => by
      have := (neighbors a c ha (by omega) e).1
      omega
    rw [missing_symm b c] at h
    exact common a c b hac ha he (by omega) (by omega) (by omega)
  obtain ⟨-,h₁,hb'⟩ := neighbors a b ha (by omega) (by omega)
  obtain ⟨-,h₂,hc'⟩ := neighbors a c ha (by omega) (by omega)
  have ha' : a.val < 40 ∧ a.val % 4 = 2 := by
    unfold price at ha
    split_ifs at ha <;> omega
  refine ⟨by omega,⟨a.val / 4,by omega⟩,?_⟩
  simp only [pocket,mem_filter,mem_univ,true_and]
  omega

private theorem prices (a b c : City) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    price a + price b + price c ≤
      (1 + missing a b) + (1 + missing a c) + (1 + missing b c) +
      ∑ r, if a ∈ pocket r ∧ b ∈ pocket r ∧ c ∈ pocket r then 1 else 0 := by
  by_cases h : 3 + missing a b + missing a c + missing b c < price a + price b + price c
  · have h₁ := price_le a
    have h₂ := price_le b
    have h₃ := price_le c
    have hsum : price a + price b + price c = 4 ∧
        ∃ r, a ∈ pocket r ∧ b ∈ pocket r ∧ c ∈ pocket r := by
      by_cases ha : price a = 2
      · exact overage a b c hab hac ha h
      by_cases hb : price b = 2
      · obtain ⟨hp,r,hr⟩ := overage b a c hab.symm hbc hb (by rw [missing_symm b a]; omega)
        exact ⟨by omega,r,hr.2.1,hr.1,hr.2.2⟩
      obtain ⟨hp,r,hr⟩ := overage c a b hac.symm hbc.symm (by omega)
        (by rw [missing_symm c a,missing_symm c b]; omega)
      exact ⟨by omega,r,hr.2.1,hr.2.2,hr.1⟩
    obtain ⟨hfour,r,hr⟩ := hsum
    have hlo : 1 ≤ ∑ q, if a ∈ pocket q ∧ b ∈ pocket q ∧ c ∈ pocket q then 1 else (0 : ℕ) := by
      exact le_trans (by simp [hr]) (single_le_sum (f := fun q =>
        if a ∈ pocket q ∧ b ∈ pocket q ∧ c ∈ pocket q then 1 else (0 : ℕ))
        (fun _ _ => Nat.zero_le _) (mem_univ r))
    omega
  omega

/-- All symmetric triple projections have positive weight on nonedges of this graph. -/
theorem outside_weight {U : City → City → City → ℝ} (hu : TripleWeights U) :
    14 / 3 ≤ objective (fun a b => (missing a b : ℝ)) (used U) := by
  have hcard : ∀ r, (pocket r).card = 3 := by decide
  have hlarge (r) : large (pocket r) := by
    constructor
    · rw [hcard]; decide
    rw [card_compl,hcard]
    decide
  have h := triple_dual hu (fun i j => 1 + missing i j) price pocket (fun _ => 1)
    hlarge prices
  have hprice : ∑ i, (price i : ℝ) = 50 := by
    rw [← Nat.cast_sum,show ∑ i, price i = 50 by decide]
    norm_num
  have hunit : objective (fun _ _ => (1 : ℝ)) (used U) = 42 := by
    unfold objective
    simp only [one_mul,hu.degree,sum_const,card_univ,nsmul_eq_mul]
    norm_num [City]
  simp only [Nat.cast_add,Nat.cast_one,hprice,hcard,Nat.cast_ofNat,one_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,objective_add,hunit] at h
  norm_num at h
  linarith

#print axioms outside_weight

theorem outside_edge {U : City → City → City → ℝ} (hu : TripleWeights U) :
    ∃ i j, i ≠ j ∧ ¬ adjacent i j ∧ 0 < used U i j := by
  by_contra! hn
  have hzero (i j : City) : (missing i j : ℝ) * used U i j = 0 := by
    by_cases hij : i = j
    · subst j
      rw [hu.diagonal,mul_zero]
    by_cases ha : adjacent i j
    · simp [missing,ha]
    have hnonneg : 0 ≤ used U i j := sum_nonneg fun k _ => hu.nonneg i j k
    rw [le_antisymm (hn i j hij ha) hnonneg,mul_zero]
  have h := outside_weight hu
  unfold objective at h
  simp only [hzero,sum_const_zero] at h
  norm_num at h

#print axioms outside_edge

end
end ToughGraph
