import FourChainLabels
import FiveChainTriangle
import PentagonExtreme

/-!
# Four-thirds tour limit for five tight chains with two tight pairs

A subtour point on `Σ i : Fin 5, W i` has tight suffix cuts on each arm `W i`.
The unions `armUnion W {i, j}` and `armUnion W {k, l}` are disjoint and tight.
A permutation `p` of `Fin 5` sends `(0, 1, 2, 3)` to `(i, j, k, l)` and gives an equivalence with
`(W (p 0) ⊕ W (p 1)) ⊕ (W (p 2) ⊕ W (p 3)) ⊕ W (p 4)`.
`five_chains_two_pairs` and `RelabelPoint` then give a metric tour at each root.
-/

namespace TightChain

open Finset
open scoped BigOperators

noncomputable section

private lemma exists_perm_disjoint_pairs {i j k l : Fin 5}
    (hij : i ≠ j) (hkl : k ≠ l)
    (hk : k ∉ ({i, j} : Finset (Fin 5))) (hl : l ∉ ({i, j} : Finset (Fin 5))) :
    ∃ p : Equiv.Perm (Fin 5), p 0 = i ∧ p 1 = j ∧ p 2 = k ∧ p 3 = l := by
  let S : Finset (Fin 5) := {i, j, k, l}
  have hS_lt : S.card < (Finset.univ : Finset (Fin 5)).card := by
    have hcard : S.card ≤ 4 := by
      calc
        S.card ≤ ({j, k, l} : Finset (Fin 5)).card + 1 := Finset.card_insert_le i {j, k, l}
        _ ≤ ({k, l} : Finset (Fin 5)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le j {k, l}) 1
        _ ≤ ({l} : Finset (Fin 5)).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le k {l}) 1) 1
        _ = 4 := by simp
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hcompl_pos : 0 < Sᶜ.card := by
    have htot := Finset.card_add_card_compl S
    rw [Finset.card_univ] at hS_lt
    omega
  obtain ⟨last, hlast_mem⟩ := Finset.card_pos.mp hcompl_pos
  have hlast : last ∉ S := Finset.mem_compl.mp hlast_mem
  have hki : k ≠ i := fun h => hk (by simp [h])
  have hkj : k ≠ j := fun h => hk (by simp [h])
  have hli : l ≠ i := fun h => hl (by simp [h])
  have hlj : l ≠ j := fun h => hl (by simp [h])
  have hlast_i : last ≠ i := fun h => hlast (by simp [S, h])
  have hlast_j : last ≠ j := fun h => hlast (by simp [S, h])
  have hlast_k : last ≠ k := fun h => hlast (by simp [S, h])
  have hlast_l : last ≠ l := fun h => hlast (by simp [S, h])
  let f : Fin 5 → Fin 5 := ![i, j, k, l, last]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      dsimp [f] at hab <;>
      first
        | rfl
        | exact absurd hab hij
        | exact absurd hab.symm hij
        | exact absurd hab hkl
        | exact absurd hab.symm hkl
        | exact absurd hab hki
        | exact absurd hab.symm hki
        | exact absurd hab hkj
        | exact absurd hab.symm hkj
        | exact absurd hab hli
        | exact absurd hab.symm hli
        | exact absurd hab hlj
        | exact absurd hab.symm hlj
        | exact absurd hab hlast_i
        | exact absurd hab.symm hlast_i
        | exact absurd hab hlast_j
        | exact absurd hab.symm hlast_j
        | exact absurd hab hlast_k
        | exact absurd hab.symm hlast_k
        | exact absurd hab hlast_l
        | exact absurd hab.symm hlast_l
  let p : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact ⟨p, rfl, rfl, rfl, rfl⟩

private def sigmaFin5Equiv (U : Fin 5 → Type) :
    ((U 0 ⊕ U 1) ⊕ (U 2 ⊕ U 3) ⊕ U 4) ≃ Σ m : Fin 5, U m where
  toFun
    | Sum.inl (Sum.inl a) => ⟨0, a⟩
    | Sum.inl (Sum.inr b) => ⟨1, b⟩
    | Sum.inr (Sum.inl (Sum.inl c)) => ⟨2, c⟩
    | Sum.inr (Sum.inl (Sum.inr d)) => ⟨3, d⟩
    | Sum.inr (Sum.inr e) => ⟨4, e⟩
  invFun
    | ⟨⟨0, _⟩, a⟩ => Sum.inl (Sum.inl a)
    | ⟨⟨1, _⟩, b⟩ => Sum.inl (Sum.inr b)
    | ⟨⟨2, _⟩, c⟩ => Sum.inr (Sum.inl (Sum.inl c))
    | ⟨⟨3, _⟩, d⟩ => Sum.inr (Sum.inl (Sum.inr d))
    | ⟨⟨4, _⟩, e⟩ => Sum.inr (Sum.inr e)
  left_inv := by
    rintro ((a | b) | ((c | d) | e)) <;> rfl
  right_inv := by
    rintro ⟨m, u⟩
    fin_cases m <;> rfl

private def chainRelabelEquiv5 (W : Fin 5 → Type) (p : Equiv.Perm (Fin 5)) :
    ((W (p 0) ⊕ W (p 1)) ⊕ (W (p 2) ⊕ W (p 3)) ⊕ W (p 4)) ≃ Σ m : Fin 5, W m :=
  (sigmaFin5Equiv (fun m => W (p m))).trans (Equiv.sigmaCongrLeft p)

/-- Give a metric tour on five tight chains with two disjoint pairs of cut weight `2`.
The tour cost is not more than `4 / 3` of the Held-Karp LP objective. -/
theorem five_chains_disjoint_pairs {W : Fin 5 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x c : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ m, W m)) = 2)
    {i j k l : Fin 5} (hij : i ≠ j) (hkl : k ≠ l)
    (hk : k ∉ ({i, j} : Finset (Fin 5))) (hl : l ∉ ({i, j} : Finset (Fin 5)))
    (hijpair : FractionalCuts.cutWeight x (armUnion W {i, j}) = 2)
    (hklpair : FractionalCuts.cutWeight x (armUnion W {k, l}) = 2)
    (r : Σ i, W i) (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  obtain ⟨p, hp0, hp1, hp2, hp3⟩ := exists_perm_disjoint_pairs hij hkl hk hl
  let V' := (W (p 0) ⊕ W (p 1)) ⊕ (W (p 2) ⊕ W (p 3)) ⊕ W (p 4)
  let e : V' ≃ Σ m : Fin 5, W m := chainRelabelEquiv5 W p
  let x' : V' → V' → ℝ := fun u v => x (e u) (e v)
  let c' : V' → V' → ℝ := fun u v => c (e u) (e v)
  have hx' : FractionalCuts.SubtourFeasible x' := HalfCuts.subtourFeasible_relabel e hx
  have htA : ∀ a : W (p 0), FractionalCuts.cutWeight x'
      ((Finset.univ.filter fun t : W (p 0) => a ≤ t).image
        (fun t => Sum.inl (Sum.inl t))) = 2 := by
    intro a
    rw [cutWeight_relabel_image e x, Finset.image_image]
    exact ht (p 0) a
  have htB : ∀ b : W (p 1), FractionalCuts.cutWeight x'
      ((Finset.univ.filter fun t : W (p 1) => b ≤ t).image
        (fun t => Sum.inl (Sum.inr t))) = 2 := by
    intro b
    rw [cutWeight_relabel_image e x, Finset.image_image]
    exact ht (p 1) b
  have htC : ∀ u : W (p 2), FractionalCuts.cutWeight x'
      ((Finset.univ.filter fun t : W (p 2) => u ≤ t).image
        (fun t => Sum.inr (Sum.inl (Sum.inl t)))) = 2 := by
    intro u
    rw [cutWeight_relabel_image e x, Finset.image_image]
    exact ht (p 2) u
  have htD : ∀ d : W (p 3), FractionalCuts.cutWeight x'
      ((Finset.univ.filter fun t : W (p 3) => d ≤ t).image
        (fun t => Sum.inr (Sum.inl (Sum.inr t)))) = 2 := by
    intro d
    rw [cutWeight_relabel_image e x, Finset.image_image]
    exact ht (p 3) d
  have htE : ∀ w : W (p 4), FractionalCuts.cutWeight x'
      ((Finset.univ.filter fun t : W (p 4) => w ≤ t).image
        (fun t => Sum.inr (Sum.inr t))) = 2 := by
    intro w
    rw [cutWeight_relabel_image e x, Finset.image_image]
    exact ht (p 4) w
  let SAB : Finset V' := Finset.univ.image (Sum.inl : W (p 0) ⊕ W (p 1) → V')
  let SCD : Finset V' := Finset.univ.image (fun t : W (p 2) ⊕ W (p 3) => Sum.inr (Sum.inl t))
  have hSAB_img : SAB.image e = armUnion W {i, j} := by
    ext ⟨m, w⟩
    simp only [SAB, armUnion, mem_image, mem_univ, true_and, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, ⟨a | b, rfl⟩, h⟩
      · have hm : p 0 = m := congrArg Sigma.fst h
        exact Or.inl (hm.symm.trans hp0)
      · have hm : p 1 = m := congrArg Sigma.fst h
        exact Or.inr (hm.symm.trans hp1)
    · rintro (rfl | rfl)
      · refine ⟨Sum.inl (Sum.inl (hp0.symm ▸ w)), ⟨Sum.inl (hp0.symm ▸ w), rfl⟩, ?_⟩
        cases hp0
        rfl
      · refine ⟨Sum.inl (Sum.inr (hp1.symm ▸ w)), ⟨Sum.inr (hp1.symm ▸ w), rfl⟩, ?_⟩
        cases hp1
        rfl
  have hSCD_img : SCD.image e = armUnion W {k, l} := by
    ext ⟨m, w⟩
    simp only [SCD, armUnion, mem_image, mem_univ, true_and, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, ⟨a | b, rfl⟩, h⟩
      · have hm : p 2 = m := congrArg Sigma.fst h
        exact Or.inl (hm.symm.trans hp2)
      · have hm : p 3 = m := congrArg Sigma.fst h
        exact Or.inr (hm.symm.trans hp3)
    · rintro (rfl | rfl)
      · refine ⟨Sum.inr (Sum.inl (Sum.inl (hp2.symm ▸ w))), ⟨Sum.inl (hp2.symm ▸ w), rfl⟩, ?_⟩
        cases hp2
        rfl
      · refine ⟨Sum.inr (Sum.inl (Sum.inr (hp3.symm ▸ w))), ⟨Sum.inr (hp3.symm ▸ w), rfl⟩, ?_⟩
        cases hp3
        rfl
  have htAB : FractionalCuts.cutWeight x' SAB = 2 := by
    rw [cutWeight_relabel_image e x, hSAB_img]
    exact hijpair
  have htCD : FractionalCuts.cutWeight x' SCD = 2 := by
    rw [cutWeight_relabel_image e x, hSCD_img]
    exact hklpair
  obtain ⟨l', hl', hcost'⟩ :=
    five_chains_two_pairs (e.symm r) hx' htA htB htC htD htE htAB htCD
      (fun u v => hc (e u) (e v)) (fun u => h0 (e u)) (fun u v w => htri (e u) (e v) (e w))
  obtain ⟨tour, htour, hpath⟩ :=
    HalfCuts.tour_relabel e.symm c' (e.symm r) (TSPRealTours.pathCost c' (e.symm r) l' (e.symm r))
      ⟨l', hl', rfl⟩
  have htour' : TSPRealTours.IsTour r tour := by
    simpa using htour
  have hpath_eq : TSPRealTours.pathCost c r tour r =
      TSPRealTours.pathCost c' (e.symm r) l' (e.symm r) := by
    simpa [c'] using hpath
  have hobj : FractionalCuts.objective c' x' = FractionalCuts.objective c x :=
    HalfCuts.objective_relabel e c x
  refine ⟨tour, htour', ?_⟩
  rw [hpath_eq, ← hobj]
  exact hcost'

/-- A half-integral point on five chains needs only one tight pair. -/
theorem five_chains_half_pair {W : Fin 5 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x c : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ m, W m)) = 2)
    (hhalf : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    {i j : Fin 5} (hij : i ≠ j) (hpair : FractionalCuts.cutWeight x (armUnion W {i,j}) = 2)
    (r : Σ i, W i) (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  obtain ⟨_, _, hkl, hk, hl, hpair'⟩ := exists_second_disjoint_tight_pair hx ht hhalf hij hpair
  exact five_chains_disjoint_pairs hx ht hij hkl hk hl hpair hpair' r hc h0 htri

#print axioms five_chains_disjoint_pairs
#print axioms five_chains_half_pair

end

end TightChain
