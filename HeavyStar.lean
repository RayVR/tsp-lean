import TightExtreme
import TripleStrength

/-!
# The slack of a star

For a city v and a set A of other cities, the star has weight at most (|A| + 2)/3.
Its slack is a sum of three nonnegative terms. Equality fixes the support of the triples at v.
-/

namespace FractionalCuts.TripleWeights
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- The mass left after two deletions gives the weight of the edge between them. -/
theorem mass_erase_pair (h : TripleWeights U) {a b : V} (hab : a ≠ b) :
    tripleMass U ((univ.erase a).erase b) =
      2 * (Fintype.card V : ℝ) - 12 + 6 * used U a b := by
  have ht : tripleMass U univ = 2 * (Fintype.card V : ℝ) := by
    change ∑ i, ∑ j, used U i j = _
    simp [h.degree,mul_comm]
  have h1 := tripleMass_erase h.arms h.centers h.diag univ (mem_univ a)
  have h2 := tripleMass_erase h.arms h.centers h.diag (univ.erase a)
    (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)
  have hs : (∑ i ∈ univ.erase a, ∑ j ∈ univ.erase a, U b i j) =
      2 - 2 * used U a b := by
    rw [sum_erase_eq_sub (mem_univ a)]
    simp only [sum_erase_eq_sub (mem_univ a),sum_sub_distrib,h.diag b a]
    have he : ∑ i, U b i a = used U b a :=
      sum_congr rfl fun i _ => h.arms b i a
    rw [he, ← h.symmetric a b]
    have hd : ∑ i, ∑ j, U b i j = 2 := h.degree b
    have hu : ∑ j, U b a j = used U a b := h.symmetric b a
    linarith
  rw [hs] at h2
  have hd : ∑ i, ∑ j, U a i j = 2 := h.degree a
  linarith

/-- Split the star slack into the enlarged set slack and two internal masses. -/
theorem star_slack (h : TripleWeights U) (v : V) (A : Finset V) (hv : v ∉ A) :
    2 * ((A.card:ℝ)+2) - 6 * (∑ a ∈ A, used U v a) =
      (2 * ((A.card:ℝ)-1) - tripleMass U (insert v A)) + tripleMass U A +
      3 * ∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, U v i j := by
  have hs (S : Finset V) :
      ∑ i ∈ S, used U v i =
        (∑ i ∈ S, ∑ j ∈ A, U v i j) + ∑ i ∈ S, ∑ j ∈ Aᶜ, U v i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_add_sum_compl A (U v i)).symm
  have hc : (∑ i ∈ Aᶜ, ∑ j ∈ A, U v i j) = ∑ i ∈ A, ∑ j ∈ Aᶜ, U v i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h.arms v j i
  have hd := h.degree v
  rw [← sum_add_sum_compl A, hs A, hs Aᶜ, hc] at hd
  rw [tripleMass_insert h.arms h.centers h.diag A hv,hs]
  linarith

/-- The star bound applies when one or more cities are external. -/
theorem star_bound (h : TripleWeights U) (v : V) (A : Finset V)
    (hv : v ∉ A) (ha : A.Nonempty) (hp : insert v A ≠ univ) :
    3 * (∑ a ∈ A, used U v a) ≤ (A.card:ℝ) + 2 ∧
    (3 * (∑ a ∈ A, used U v a) = (A.card:ℝ) + 2 →
      tripleMass U (insert v A) = 2 * ((A.card:ℝ)-1) ∧ tripleMass U A = 0 ∧
        ∀ i ∉ A, ∀ j ∉ A, U v i j = 0) := by
  have hc : 2 ≤ (insert v A).card := by
    rw [card_insert_of_not_mem hv]
    exact Nat.add_le_add_right (card_pos.mpr ha) 1
  have hs := h.sparse _ hc hp
  rw [card_insert_of_not_mem hv,Nat.cast_add,Nat.cast_one] at hs
  have he := h.star_slack v A hv
  have hi : 0 ≤ tripleMass U A :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.nonneg _ _ _
  have hn (i) : 0 ≤ ∑ j ∈ Aᶜ, U v i j := sum_nonneg fun _ _ => h.nonneg _ _ _
  have ho : 0 ≤ ∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, U v i j := sum_nonneg fun i _ => hn i
  refine ⟨by linarith,fun ht => ⟨by linarith,by linarith,?_⟩⟩
  have hz : ∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, U v i j = 0 := by linarith
  intro i hi j hj
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => h.nonneg v i _)).mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz i (mem_compl.mpr hi))
    j (mem_compl.mpr hj)

omit [DecidableEq V] in
theorem ne_of_heavy (h : TripleWeights U) {v a : V} (ha : used U v a = 2/3) :
    v ≠ a := by
  rintro rfl
  rw [h.diagonal] at ha
  norm_num at ha

omit [DecidableEq V] in
/-- Two edges of weight two thirds force one full triple.
Every positive triple at their common city uses at least one of them. -/
theorem heavy_pair (h : TripleWeights U) (hn : 4 ≤ Fintype.card V)
    {v a b : V} (ha : used U v a = 2/3) (hb : used U v b = 2/3) (hab : a ≠ b) :
    U v a b = 1/3 ∧ ∀ i, i ≠ a → i ≠ b → ∀ j, j ≠ a → j ≠ b → U v i j = 0 := by
  classical
  have hva := h.ne_of_heavy ha
  have hvb := h.ne_of_heavy hb
  have hv : v ∉ ({a,b} : Finset V) := by simp [hva,hvb]
  have hp : insert v ({a,b} : Finset V) ≠ univ := by
    intro he
    have := congrArg Finset.card he
    rw [card_insert_of_not_mem hv,card_pair hab,card_univ] at this
    omega
  obtain ⟨ht,_,hzero⟩ := (h.star_bound v {a,b} hv (by simp) hp).2
    (by rw [sum_pair hab,card_pair hab,ha,hb]; norm_num)
  rw [tripleMass_three h.arms h.centers h.diag hva hvb hab,card_pair hab] at ht
  norm_num at ht
  exact ⟨by linarith,fun i ia ib j ja jb =>
    hzero i (by simp [ia,ib]) j (by simp [ja,jb])⟩

omit [DecidableEq V] in
/-- The edge between two heavy neighbors has weight one third. -/
theorem heavy_skip (h : TripleWeights U) (hn : 5 ≤ Fintype.card V)
    {v a b : V} (ha : used U v a = 2/3) (hb : used U v b = 2/3) (hab : a ≠ b) :
    used U a b = 1/3 := by
  classical
  have hva := h.ne_of_heavy ha
  have hvb := h.ne_of_heavy hb
  have ht := (h.heavy_pair (by omega) ha hb hab).1
  have hlo : U a b v ≤ used U a b :=
    single_le_sum (f := U a b) (fun _ _ => h.nonneg _ _ _) (mem_univ v)
  rw [h.arms a b v,h.centers a v b,ht] at hlo
  let S : Finset V := {v,a,b}
  have hc : S.card = 3 := by simp [S,hva,hvb,hab]
  have ht := card_add_card_compl S
  have hs := h.cut_slack S ⟨by omega,by omega⟩
  rw [HalfCuts.slack,cutWeight_eq_two_mul_card_sub h.degree,hc] at hs
  simp [crossWeight,S,hva,hvb,hab,h.diagonal,h.symmetric a v,h.symmetric b v,h.symmetric b a,ha,hb] at hs
  linarith

/-- The graph of edges with weight two thirds has maximum degree two. -/
theorem heavy_degree_le_two (h : TripleWeights U) (hn : 5 ≤ Fintype.card V)
    (v : V) : (univ.filter fun a => used U v a = 2/3).card ≤ 2 := by
  by_contra! he
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp he
  have h1 := (mem_filter.mp ha).2
  have h2 := (mem_filter.mp hb).2
  have h3 := (mem_filter.mp hc).2
  let A : Finset V := {a,b,c}
  have hA : A.card = 3 := by simp [A,hab,hac,hbc]
  have hv : v ∉ A := by simp [A,h.ne_of_heavy h1,h.ne_of_heavy h2,h.ne_of_heavy h3]
  have hp : insert v A ≠ univ := by
    intro hh
    have := congrArg Finset.card hh
    rw [card_insert_of_not_mem hv,hA,card_univ] at this
    omega
  have ht := (h.star_bound v A hv (by simp [A]) hp).1
  rw [hA] at ht
  norm_num [A,hab,hac,hbc,h1,h2,h3] at ht

#print axioms star_bound
#print axioms heavy_pair
#print axioms heavy_skip
#print axioms heavy_degree_le_two
end
end FractionalCuts.TripleWeights
