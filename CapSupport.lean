import RailOdd
import RailCopies

/-!
# Support size for variable rail lengths

Disjoint simple rails contribute unit edges. The cap permutation contributes half edges.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture RailBridge

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

-- The two ports of disjoint simple rails are distinct.
omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem port_injective (r : V) (L : I → List V)
    (hall : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) :
    Function.Injective (portCity r L) := by
  rintro ⟨i, b⟩ ⟨j, e⟩ heq
  have hij : i = j := by
    by_contra hne
    exact hd i j hne (portCity_mem r L hL (i, b))
      (heq ▸ portCity_mem r L hL (j, e))
  subst j
  have hne := H_ne_D r L hall hL i
  cases b <;> cases e <;> simp [portCity, hne, hne.symm] at heq ⊢

omit [Fintype V] in
private theorem cap_lines_zero (r : V) (L : I → List V)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length)
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (p : I × Bool) :
    ∑ i, line (edgeInd (portCity r L p) (portCity r L (R p))) (L i) = 0 := by
  rw [← sum_railEdges L (edgeInd (portCity r L p) (portCity r L (R p))) univ]
  apply sum_eq_zero
  intro e _
  simp only [mem_univ, if_true]
  have h₁ : (railEnds L e).1 ∈ L e.1 := by
    unfold railEnds
    exact List.get_mem _ _
  have h₂ : (railEnds L e).2 ∈ L e.1 := by
    unfold railEnds
    exact List.get_mem _ _
  by_cases hi : e.1 = p.1
  · have hb₁ : (railEnds L e).1 ≠ portCity r L (R p) := by
      intro heq
      exact hd e.1 (R p).1 (hi.trans_ne (hR p)) h₁
        (heq ▸ portCity_mem r L hL (R p))
    have hb₂ : (railEnds L e).2 ≠ portCity r L (R p) := by
      intro heq
      exact hd e.1 (R p).1 (hi.trans_ne (hR p)) h₂
        (heq ▸ portCity_mem r L hL (R p))
    simp [edgeInd, hb₁, hb₂]
  · have ha₁ : (railEnds L e).1 ≠ portCity r L p := by
      intro heq
      exact hd e.1 p.1 hi h₁ (heq ▸ portCity_mem r L hL p)
    have ha₂ : (railEnds L e).2 ≠ portCity r L p := by
      intro heq
      exact hd e.1 p.1 hi h₂ (heq ▸ portCity_mem r L hL p)
    simp [edgeInd, ha₁, ha₂]

omit [Fintype V] [DecidableEq I] in
private theorem cap_sum_one (r : V) (L : I → List V)
    (hall : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length)
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (hsep : ∀ p, R (R p) ≠ p) (p : I × Bool) :
    portSum r L R (edgeInd (portCity r L p) (portCity r L (R p))) = 1 := by
  have hinj := port_injective r L hall hd hL
  have hpR : portCity r L p ≠ portCity r L (R p) := by
    intro h
    exact hR p (congrArg Prod.fst (hinj h))
  unfold portSum
  rw [sum_eq_single p]
  · simp [edgeInd, hpR]
  · intro q _ hqp
    have hfirst : ¬ (portCity r L q = portCity r L p ∧
        portCity r L (R q) = portCity r L (R p)) := by
      rintro ⟨h, _⟩
      exact hqp (hinj h)
    have hsecond : ¬ (portCity r L q = portCity r L (R p) ∧
        portCity r L (R q) = portCity r L p) := by
      rintro ⟨h₁, h₂⟩
      have hq : q = R p := hinj h₁
      have hrq : R q = p := hinj h₂
      subst q
      exact hsep p hrq
    simp [edgeInd, hfirst, hsecond]
  · intro h
    exact (h (mem_univ p)).elim

/-- Each directed cap arc has weight one half. -/
theorem cap_half (r : V) (L : I → List V)
    (hall : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) {R : Equiv.Perm (I × Bool)}
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hsep : ∀ p, R (R p) ≠ p) (p : I × Bool) :
    x (portCity r L p) (portCity r L (R p)) = 1 / 2 := by
  rw [← CutObjectives.objective_edge_value hx.symm]
  rw [hv _ (edgeInd_symm _ _), cap_lines_zero r L hd hL R hR p,
    cap_sum_one r L hall hd hL R hR hsep p]
  norm_num

omit [DecidableEq I] in
theorem same_rail_ne_half (r : V) (L : I → List V)
    (R : Equiv.Perm (I × Bool))
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) (hs : 3 ≤ Fintype.card V)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (i : I) (a b : V) (ha : a ∈ L i) (hb : b ∈ L i) : x a b ≠ 1 / 2 := by
  have unique_rail {u : V} {i j : I} (hi : u ∈ L i) (hj : u ∈ L j) : i = j := by
    by_contra hij
    exact hd i j hij hi hj
  intro hab
  rcases cap_entries r L R hs hx hv a b with h | h | ⟨_, p, hp⟩
  · linarith
  · linarith
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hR p ((unique_rail (portCity_mem r L hL p) ha).trans
      (unique_rail (portCity_mem r L hL (R p)) hb).symm)
  exact hR p ((unique_rail (portCity_mem r L hL p) hb).trans
    (unique_rail (portCity_mem r L hL (R p)) ha).symm)

/-- A rail point has the exact number of positive ordered entries. -/
theorem cap_support_count (r : V) (L : I → List V)
    (R : Equiv.Perm (I × Bool))
    (hall : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length)
    (hs : 3 ≤ Fintype.card V)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2)
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p) :
    (univ.filter fun ab : V × V => 0 < x ab.1 ab.2).card =
      2 * (Fintype.card V + Fintype.card I) := by
  let c := fun a b => if x a b = 1 / 2 then (1 : ℝ) else 0
  have hc (a b) : c a b = c b a := by simp only [c, hx.symm a b]
  have hentry (a b) : x a b + c a b * x a b =
      if 0 < x a b then 1 else 0 := by
    rcases cap_entries r L R hs hx hv a b with h | h | ⟨h, _⟩ <;>
      norm_num [c, h]
  have hsame := same_rail_ne_half r L R hd hL hs hx hv hR
  have hlines : ∑ i, line c (L i) = 0 := by
    rw [← sum_railEdges L c univ]
    apply sum_eq_zero
    intro e _
    have h₁ : (railEnds L e).1 ∈ L e.1 := by
      unfold railEnds
      exact List.get_mem _ _
    have h₂ : (railEnds L e).2 ∈ L e.1 := by
      unfold railEnds
      exact List.get_mem _ _
    simp only [mem_univ, if_true, c]
    rw [if_neg (hsame e.1 _ _ h₁ h₂)]
  have hp (p : I × Bool) :
      c (portCity r L p) (portCity r L (R p)) = 1 := by
    simp [c, cap_half r L hall hd hL hx hv hR hsep p]
  have hcx : objective c x = Fintype.card I := by
    rw [hv c hc, hlines]
    simp only [zero_add, portSum, hp, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_bool]
    norm_num [Nat.cast_mul]
  have hsumx : (∑ ab : V × V, x ab.1 ab.2) = 2 * Fintype.card V := by
    rw [Fintype.sum_prod_type]
    simp_rw [hx.row_sum]
    rw [sum_const]
    simp [nsmul_eq_mul]
    ring
  have hsumc : (∑ ab : V × V, c ab.1 ab.2 * x ab.1 ab.2) =
      2 * Fintype.card I := by
    unfold objective at hcx
    rw [← Fintype.sum_prod_type'] at hcx
    linarith
  have hsupp : (∑ ab : V × V,
      if 0 < x ab.1 ab.2 then (1 : ℝ) else 0) =
      2 * (Fintype.card V + Fintype.card I) := by
    calc
      _ = ∑ ab : V × V,
          (x ab.1 ab.2 + c ab.1 ab.2 * x ab.1 ab.2) := by
            apply sum_congr rfl
            intro ab _
            exact (hentry ab.1 ab.2).symm
      _ = (∑ ab : V × V, x ab.1 ab.2) +
          ∑ ab : V × V, c ab.1 ab.2 * x ab.1 ab.2 := sum_add_distrib
      _ = _ := by rw [hsumx, hsumc]; ring
  rw [sum_boole (fun ab : V × V => 0 < x ab.1 ab.2) univ] at hsupp
  exact_mod_cast hsupp

#print axioms port_injective
#print axioms cap_half
#print axioms cap_support_count

end

end RailBridge.Subdivision
