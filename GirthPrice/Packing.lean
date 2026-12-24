import GirthPrice.Growth
import GirthPrice.Bound
import MarkedAtoms
import FirstTour

/-!
# Disjoint connected shores with few boundary edges
-/

namespace RailBridge.Uniform
open Finset Paired
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A : Finset V}

omit [Fintype V] [DecidableEq E] in
private theorem two_of_dense (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : A.Nonempty) (hd : A.card ≤ (inside g A).card) : 2 ≤ A.card := by
  by_contra! h
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show A.card = 1 by have := ha.card_pos; omega)
  obtain ⟨e, he⟩ := card_pos.mp (ha.card_pos.trans_le hd)
  obtain ⟨hx,hy⟩ := mem_inside.mp he
  exact hl e ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)

/-- Count just the parts with fewer than twice q boundary edges. -/
theorem packed_deficit {w L q d : ℕ} (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hsize : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ Aᶜ.card → w ≤ (border g A).card)
    (hpack : ∀ F : Finset (Finset V), (F : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ F, 2 ≤ A.card ∧ 2 ≤ Aᶜ.card ∧ Joins g univ A ∧
        A.card ≤ (inside g A).card ∧ (border g A).card < 2 * q) → F.card ≤ L)
    (hL : (2 * q - w) * L ≤ 2 * q + d)
    (C : Finpartition (univ : Finset V))
    (hc : ∀ A ∈ C.parts, Joins g univ A ∧ A.card ≤ (inside g A).card) :
    (∑ A ∈ C.parts, (2 * q - (border g A).card)) ≤ 2 * q + d := by
  by_cases h : C.parts.card ≤ 1
  · calc
      _ ≤ ∑ _A ∈ C.parts, 2 * q := sum_le_sum fun _ _ => Nat.sub_le _ _
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        have := Nat.mul_le_mul_right (2 * q) h
        omega
  have htwo (A) (hA : A ∈ C.parts) : 2 ≤ A.card :=
    two_of_dense hl (C.nonempty_of_mem_parts hA) (hc A hA).2
  have hother (A) (hA : A ∈ C.parts) : 2 ≤ Aᶜ.card := by
    obtain ⟨U,hu,W,hw,hne⟩ := one_lt_card.mp (lt_of_not_ge h)
    obtain ⟨D,hd,hn⟩ : ∃ D ∈ C.parts, D ≠ A := by
      by_cases hD : U = A
      · exact ⟨W,hw,by rwa [← hD,ne_comm]⟩
      exact ⟨U,hu,hD⟩
    have hdis : Disjoint D A := C.disjoint hd hA hn
    apply (htwo D hd).trans
    exact card_le_card fun v hv => mem_compl.mpr (disjoint_left.mp hdis hv)
  let F := C.parts.filter fun A => (border g A).card < 2 * q
  have hF : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact C.disjoint (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne
  have hcard : F.card ≤ L := by
    refine hpack F hF fun A ha => ?_
    obtain ⟨hA,hn⟩ := mem_filter.mp ha
    exact ⟨htwo A hA,hother A hA,(hc A hA).1,(hc A hA).2,hn⟩
  calc
    _ = ∑ A ∈ F, (2 * q - (border g A).card) := by
      symm
      refine sum_subset (filter_subset _ _) fun A ha hn => ?_
      exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun hlt => hn (mem_filter.mpr ⟨ha,hlt⟩)))
    _ ≤ ∑ _A ∈ F, (2 * q - w) := by
      refine sum_le_sum fun A ha => Nat.sub_le_sub_left ?_ _
      have hA := (mem_filter.mp ha).1
      exact hsize A (htwo A hA) (hother A hA)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,Nat.mul_comm]
      exact le_trans (Nat.mul_le_mul_left _ hcard) hL

#print axioms RailBridge.Uniform.packed_deficit

open TSPRealTours FractionalCuts

/-- Two disjoint narrow shores are permitted. A third one would need a separate argument. -/
theorem two_shore_tours [Nontrivial V] (o : V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hpack : ∀ F : Finset (Finset V), (F : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ F, 2 ≤ A.card ∧ 2 ≤ Aᶜ.card ∧ Joins g univ A ∧
        A.card ≤ (inside g A).card ∧ (border g A).card < 12) → F.card ≤ 2) :
    ∃ l : Fin 6 × Bool → List V, (∀ a, IsTour o (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, pathCost c o (l a) o) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  have hw (A : Finset V) (ha : 2 ≤ A.card) (hb : 2 ≤ Aᶜ.card) : 6 ≤ (border g A).card := by
    rw [card_border_eq_boundary]
    exact h6 A ha hb
  have hd := packed_deficit (d := 0) (q := 6) hl hw hpack (by decide)
  obtain ⟨l,ht,hcost⟩ := deficit_tours o hg hl hd (connected_of_four_cuts hg.cuts)
  refine ⟨l,ht,fun c cs cz cn ct => ?_⟩
  let w := fun e => c (g e).1 (g e).2
  have hn (e) (_ : e ∈ (univ : Finset E)) : 0 ≤ w e := cn _ _
  have h := hcost c cs cz cn ct (∑ e, w e) (sum_nonneg hn)
    (fun e he => single_le_sum hn he)
  norm_num at h
  linarith

#print axioms RailBridge.Uniform.two_shore_tours

end
end RailBridge.Uniform

/-!
# A price bound from short cycles and the size of a shore
-/

namespace RailBridge.Uniform
open Finset Paired
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {B : Finset V} {r k : ℕ}

omit [Fintype E] [DecidableEq E] in
private theorem disjoint_count {F : Finset (Finset V)}
    (hf : (F : Set (Finset V)).PairwiseDisjoint id)
    (B : Finset V) {M : ℕ} (hm : 0 < M)
    (hlarge : ∀ A ∈ F, Disjoint A B → M ≤ A.card) :
    F.card ≤ B.card + (Fintype.card V - B.card) / M := by
  let H := F.filter fun A => ¬ Disjoint A B
  let L := F.filter fun A => Disjoint A B
  have hH : H.card ≤ B.card := by
    have hp : (H : Set (Finset V)).PairwiseDisjoint (fun A => A ∩ B) := by
      intro A ha D hd hne
      exact Disjoint.mono inter_subset_left inter_subset_left
        (hf (mem_filter.mp ha).1 (mem_filter.mp hd).1 hne)
    calc
      H.card = ∑ _A ∈ H, 1 := by simp
      _ ≤ ∑ A ∈ H, (A ∩ B).card := by
        refine sum_le_sum fun A ha => ?_
        obtain ⟨v,hv,hb⟩ := not_disjoint_iff.mp (mem_filter.mp ha).2
        exact card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,hb⟩⟩
      _ = (H.biUnion fun A => A ∩ B).card := (card_biUnion hp).symm
      _ ≤ _ := card_le_card fun v hv => by
        obtain ⟨A,_,h⟩ := mem_biUnion.mp hv
        exact (mem_inter.mp h).2
  have hL : L.card ≤ (Fintype.card V - B.card) / M := by
    have hp : (L : Set (Finset V)).PairwiseDisjoint id :=
      fun _ ha _ hd hne => hf (mem_filter.mp ha).1 (mem_filter.mp hd).1 hne
    rw [Nat.le_div_iff_mul_le hm]
    calc
      L.card * M = ∑ _A ∈ L, M := by simp
      _ ≤ ∑ A ∈ L, A.card := sum_le_sum fun A ha =>
        hlarge A (mem_filter.mp ha).1 (mem_filter.mp ha).2
      _ = (L.biUnion id).card := (card_biUnion hp).symm
      _ ≤ Bᶜ.card := card_le_card fun v hv => by
        obtain ⟨A,ha,h⟩ := mem_biUnion.mp hv
        exact mem_compl.mpr (disjoint_left.mp (mem_filter.mp ha).2 h)
      _ = _ := card_compl B
  have hH' : H = F \ L := by ext A; simp [H,L]; tauto
  have ht : H.card + L.card = F.card := by
    rw [hH']
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

open TSPRealTours FractionalCuts

/-- Only cycles shorter than k need to meet the specified vertex set. -/
theorem sparse_cycle_tours [Nontrivial V] {q : ℕ} {S : Finset E}
    (o : V) (hq : 1 ≤ q) (hr : q + 1 + 2 * r ≤ k) (h4 : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : ∀ U : Finset V, Disjoint U B → 2 ≤ U.card → U.card < k →
      (inside g U).card < U.card) (hs : Connected g S) :
    let d := ((2 * q - 4) * (B.card + (Fintype.card V - B.card) / (q - 1 + 3 ^ r)) - 2 * q)
    ∃ l : Fin q × Bool → List V, (∀ a, IsTour o (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ top : ℝ, 0 ≤ top → (∀ e ∈ S, c (g e).1 (g e).2 ≤ top) →
      (∑ a, pathCost c o (l a) o) ≤
        2 * (q + 2 : ℝ) * objective c (graphPoint 4 g) + 2 * d * top := by
  intro d
  have hw (A : Finset V) (ha : 2 ≤ A.card) (hb : 2 ≤ Aᶜ.card) : 4 ≤ (border g A).card := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Aᶜ.card by omega)
    rw [card_border_eq_boundary]
    exact h4.cuts _ ⟨u,v,by simp [hu,mem_compl.mp hv]⟩
  refine deficit_tours o h4 hl (packed_deficit (L := (B.card + (Fintype.card V - B.card) / (q - 1 + 3 ^ r))) hl hw ?_
    (by dsimp [d]; omega)) hs
  intro F hF hp
  apply disjoint_count hF B (by positivity)
  intro A ha hd
  obtain ⟨h2,_,hj,hi,hc⟩ := hp A ha
  have hka : k ≤ A.card := le_of_not_gt (fun h => (not_lt.mpr hi) (hg A hd h2 h))
  have hdeg (v : V) : (border g {v}).card = 4 := by
    have hv : border g {v} = Paired.star g v := by ext; simp [Paired.star]
    rw [hv,h4.degree]
  exact large_shore hl hdeg (fun U hu => hg U (hd.mono_left hu))
    (by omega) hj (by omega) (by omega)

#print axioms RailBridge.Uniform.sparse_cycle_tours

/-- All metrics within the price bound use one fixed list of tours. -/
theorem sparse_cycle_four_thirds [Nontrivial V] {q : ℕ} {S : Finset E}
    (o : V) (hq : 6 ≤ q) (hr : q + 1 + 2 * r ≤ k) (h4 : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : ∀ U : Finset V, Disjoint U B → 2 ≤ U.card → U.card < k →
      (inside g U).card < U.card) (hs : Connected g S) :
    let d := ((2 * q - 4) * (B.card + (Fintype.card V - B.card) / (q - 1 + 3 ^ r)) - 2 * q)
    ∃ l : Fin q × Bool → List V, (∀ a, IsTour o (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ top : ℝ, 0 ≤ top → (∀ e ∈ S, c (g e).1 (g e).2 ≤ top) →
      3 * d * top ≤ ((q : ℝ) - 6) * objective c (graphPoint 4 g) →
      (∑ a, pathCost c o (l a) o) / (2 * q) ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  intro d
  obtain ⟨l,ht,hcost⟩ := sparse_cycle_tours o (q := q) (by omega) hr h4 hl hg hs
  refine ⟨l,ht,fun c cs cz cn ct top hp hcap hbudget => ?_⟩
  have h := hcost c cs cz cn ct top hp hcap
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [div_le_iff₀ (by positivity)]
  dsimp [d] at hbudget
  linarith

#print axioms RailBridge.Uniform.sparse_cycle_four_thirds

end
end RailBridge.Uniform
