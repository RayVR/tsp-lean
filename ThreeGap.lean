import PairBudget
import SmallParityTotals
import EvenTerminals
import FourPeriods

/-!
# No gap of three with an even denominator
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {A B : Finset V} {L R K : Multiset (Finset V)} {q : V → ℕ}
    {k : ℕ} {H : Finset V} {r : V} {z : ℝ} {X : Finset V}

private theorem parity_count (hu : TripleWeights U)
    (hk : 0 < k) (hke : Even k)
    (hD : ∀ i j, lengthSum L i j = across A i j + across B i j + lengthSum R i j)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hab : Disjoint A B) (hev : ∀ i ∈ A ∪ B, Even (q i))
    (hA : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0)
    (hB : ∀ i ∈ B, ∀ j ∈ B, lengthSum L i j = 0)
    (hr : ∀ S ∈ R, r ∉ S)
    (ho : OrientedParity r (extendLeaves q A B) R K z)
    (hlen : ∀ i j, lengthSum K i j = lengthSum R i j)
    (hX : ∀ i ∈ X, Even (q i) ∧ ¬ k ∣ q i)
    (ha : large A) (hb : large B) (hK : ∀ S ∈ K, large S)
    (hsize : L.card = K.card + 2) (hc : 3 ≤ L.card)
    (hmark : L.card = 3 → X.Nonempty → (X ∩ (A ∪ B)).Nonempty)
    (hprice : weigh U (triError k q (lengthSum L)) + totalSpare U L + L.card < 9) :
    2 * X.card + (∑ i, q i % 2) ≤ L.card + 2 ∨
      L.card = 3 ∧ (∑ i, q i % 2) ≤ 3 ∧ 2 * X.card + (∑ i, q i % 2) ≤ 7 := by
  let H := X \ (A ∪ B)
  have hcount : H.card + ((X ∩ A).card + (X ∩ B).card) = X.card := by
    have h := card_sdiff_add_card_inter X (A ∪ B)
    rw [inter_union_distrib_left,card_union_of_disjoint
      (hab.mono inter_subset_right inter_subset_right)] at h
    exact h
  have hn : leafOddMass q = ((∑ i, q i % 2 : ℕ) : ℝ) := by
    simp [leafOddMass]
  have h0 := pair_budget (H := ∅) hu hk hke hD he hab hev hA hB hr ho hlen hX
    (by simp) ha hb hK hsize
  have hem : contained (∅ : Finset V) = 0 := by
    funext i j l
    simp [contained,hits]
  rw [hem,map_zero,card_empty,Nat.cast_zero,if_pos rfl,hn] at h0
  have hp : L.card + (∑ i, q i % 2) + 2 * ((X ∩ A).card + (X ∩ B).card) < 9 := by
    have ht : (L.card : ℝ) + ((∑ i, q i % 2 : ℕ) : ℝ) +
        2 * (((X ∩ A).card : ℝ) + (X ∩ B).card) < 9 := by linarith
    exact_mod_cast ht
  by_cases h2 : 2 ≤ H.card
  · left
    have hH (i : V) (hi : i ∈ H) : i ∉ A ∪ B ∧ Even (q i) ∧ ¬ k ∣ q i :=
      ⟨(mem_sdiff.mp hi).2,hX i (mem_sdiff.mp hi).1⟩
    have hh : large H := by
      refine ⟨h2, ha.1.trans (card_le_card ?_)⟩
      exact fun i hi => mem_compl.mpr fun h => (hH i h).1 (mem_union_left _ hi)
    have hbound := pair_budget hu hk hke hD he hab hev hA hB hr ho hlen hX hH ha hb hK hsize
    rw [if_neg (card_pos.mp (by omega : 0 < H.card)).ne_empty,hn] at hbound
    have hcount' : (H.card : ℝ) + (((X ∩ A).card : ℝ) + (X ∩ B).card) = X.card := by
      exact_mod_cast hcount
    have hsize' : (L.card : ℝ) = (K.card : ℝ) + 2 := by exact_mod_cast hsize
    have ht : 2 * (X.card : ℝ) + ((∑ i, q i % 2 : ℕ) : ℝ) < L.card + (3 : ℝ) := by
      linarith only [hbound,hcount',hsize',hprice,weigh_contained hu hh]
    have hlt : 2 * X.card + (∑ i, q i % 2) < L.card + 3 := by exact_mod_cast ht
    omega
  by_cases ht : L.card = 3
  · by_cases hX' : X.Nonempty
    · right
      have hm := card_pos.mpr (hmark ht hX')
      rw [inter_union_distrib_left,card_union_of_disjoint
        (hab.mono inter_subset_right inter_subset_right)] at hm
      omega
    · rw [not_nonempty_iff_eq_empty.mp hX',card_empty]
      omega
  omega

/-- For an even denominator, each violation has a gap of four or more. -/
theorem even_violation_gap (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (hke : Even k)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hf : objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) (used U) <
        (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ)) :
    4 ≤ k * ((L.card + ∑ v, q v) ⌈/⌉ k) - (L.card + ∑ v, q v) := by
  let N := L.card + ∑ v, q v
  let g := k * (N ⌈/⌉ k) - N
  change 4 ≤ g
  have hg : 3 ≤ g ∧ g < k ∧ L.card < 3 * g := violation_gap hu hk r L q hm hl he hf
  by_contra! hlt
  have hg3 : g = 3 := by omega
  have hk4 : 4 ≤ k := by omega
  have hb := triangle_budget hu hk q L he hf
  change _ + _ + (L.card : ℝ) < 3 * (g : ℝ) at hb
  rw [hg3] at hb
  norm_num at hb
  obtain ⟨hthree,hdiam,_⟩ := branch_obstruction hu.feasible hk r L q
    (fun S hs => ⟨(hm S hs).1.proper.1,(hm S hs).2⟩) hl he hf
  have hcard := hthree.trans L.toFinset_card_le
  change ∀ a b, lengthSum L a b + k ≤ L.card + g at hdiam
  have hodd := odd_budget hu hk hke r q L hl (fun S hs => (hm S hs).2) he
    (fun S hs => (hm S hs).1)
  have hbudget : L.card + ∑ i, q i % 2 ≤ 7 := by
    apply parity_total_le_seven q k L.card hke
    · refine ⟨N ⌈/⌉ k,?_⟩
      change N + 3 = _
      unfold g at hg3
      omega
    · rw [Nat.cast_sum]
      unfold leafOddMass at hodd
      linarith only [hodd,hb]
  obtain ⟨A,B,R,ha,hb',hab,hev,⟨s,hR,hlR⟩,hcardR,hD,hA,hB,hmark⟩ :=
    even_terminals q r L hm hl hcard he (fun a b => by have := hdiam a b; omega) hbudget
  have hkmax : 2 + k ≤ L.card + 3 := by
    obtain ⟨a,ha⟩ := ha.proper.1
    obtain ⟨b,hb⟩ := hb'.proper.1
    have h := hdiam a b
    rw [hD a b,hg3] at h
    have ha' : a ∉ B := disjoint_left.mp hab ha
    have hb'' : b ∉ A := disjoint_left.mp hab.symm hb
    simp [across,ha,hb,ha',hb''] at h
    omega
  have hr (S : Finset V) (hs : S ∈ R) := (hR S hs).2
  obtain ⟨K,z,hcardK,hK,hlen,ho⟩ := exists_oriented_parity s (extendLeaves q A B) R
    (peel_laminar R hlR) hr (extendLeaves_even hD he) (fun S hs => (hR S hs).1)
  let X := univ.filter fun i => Even (q i) ∧ ¬ k ∣ q i
  have hX (i : V) (hi : i ∈ X) := (mem_filter.mp hi).2
  have hsel (hm3 : L.card = 3) (hne : X.Nonempty) : (X ∩ (A ∪ B)).Nonempty := by
    have hk' : k = 4 := by omega
    have hm' (i : V) : i ∈ X ↔ q i % 4 = 2 := by
      simp only [X,mem_filter,mem_univ,true_and,Nat.even_iff,hk',Nat.dvd_iff_mod_eq_zero]
      omega
    obtain ⟨i,hi⟩ := hne
    obtain ⟨j,hj,hj'⟩ := hmark hm3 ⟨i,(hm' i).mp hi⟩
    exact ⟨j,mem_inter.mpr ⟨(hm' j).mpr hj',hj⟩⟩
  have hcnt := parity_count hu hk hke hD he hab hev hA hB hr ho hlen hX ha hb' hK
    (by omega) hcard hsel hb
  have hsmall := small_parity_residue_bound q k L.card hk4 hke hkmax hbudget hcnt
  exact (not_lt.mpr (four_periods hu.feasible hn hk L q
    (fun S hs => (hm S hs).1.proper) he hsmall)) hf

#print axioms even_violation_gap
end
end HalfCuts
