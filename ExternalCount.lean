import PortRank

/-!
# Sparsity bound for external edges

An extreme subtour point `x` has tight suffix cuts on finite linear blocks `W i`.
Two nonzero edges between different blocks with the same endpoint ports are the same edge.
The port map sends each nonzero edge between different blocks to a nonzero entry of `portWeight legPort x`.
The rank bound applies to the external edges.
The compression also preserves all common denominators.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

section Collision

variable {I V : Type*} [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Show that two nonzero edges between different blocks with the same endpoint ports are the same edge. -/
theorem port_injective_on_edges (port : V → I × Bool) {x : V → V → ℝ}
    (hx : ∀ u v, x u v = x v u)
    (hrig : ∀ z : V → V → ℝ,
      (∀ u v, z u v = z v u) →
      (∀ u v, x u v = 0 → z u v = 0) →
      (∀ u v, (port u).1 = (port v).1 → z u v = 0) →
      portWeight port z = portWeight port x →
      ∀ u v, (port u).1 ≠ (port v).1 → z u v = x u v)
    {u v u' v' : V}
    (h : (port u).1 ≠ (port v).1)
    (hp : port u = port u')
    (hq : port v = port v')
    (he : x u v ≠ 0)
    (he' : x u' v' ≠ 0) :
    u = u' ∧ v = v' := by
  let ind (s t a b : V) : ℝ := if a = s ∧ b = t then 1 else 0
  let δ (a b : V) : ℝ := ind u v a b + ind v u a b - ind u' v' a b - ind v' u' a b
  let z (a b : V) : ℝ := externalWeight port x a b + δ a b
  have hδ_symm (a b : V) : δ a b = δ b a := by
    dsimp only [δ, ind]
    have h1 : (a = u ∧ b = v) ↔ (b = v ∧ a = u) := and_comm
    have h2 : (a = v ∧ b = u) ↔ (b = u ∧ a = v) := and_comm
    have h3 : (a = u' ∧ b = v') ↔ (b = v' ∧ a = u') := and_comm
    have h4 : (a = v' ∧ b = u') ↔ (b = u' ∧ a = v') := and_comm
    simp only [h1, h2, h3, h4]
    ring
  have hz_symm (a b : V) : z a b = z b a := by
    dsimp only [z]
    rw [hδ_symm a b]
    unfold externalWeight
    by_cases hblk : (port a).1 = (port b).1
    · simp [hblk]
    · simp [hblk, Ne.symm hblk, hx a b]
  have hz_supp (a b : V) (h0 : x a b = 0) : z a b = 0 := by
    have hext0 : externalWeight port x a b = 0 := by
      unfold externalWeight
      split_ifs <;> simp [h0]
    have h1 : ¬ (a = u ∧ b = v) := by
      rintro ⟨rfl, rfl⟩
      exact he h0
    have h2 : ¬ (a = v ∧ b = u) := by
      rintro ⟨rfl, rfl⟩
      exact he (by rw [hx]; exact h0)
    have h3 : ¬ (a = u' ∧ b = v') := by
      rintro ⟨rfl, rfl⟩
      exact he' h0
    have h4 : ¬ (a = v' ∧ b = u') := by
      rintro ⟨rfl, rfl⟩
      exact he' (by rw [hx]; exact h0)
    dsimp only [z, δ, ind]
    rw [hext0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    ring
  have hz_same (a b : V) (hblk : (port a).1 = (port b).1) : z a b = 0 := by
    have hext0 : externalWeight port x a b = 0 := by
      simp [externalWeight, hblk]
    have h1 : ¬ (a = u ∧ b = v) := by
      rintro ⟨rfl, rfl⟩
      exact h hblk
    have h2 : ¬ (a = v ∧ b = u) := by
      rintro ⟨rfl, rfl⟩
      exact h hblk.symm
    have h3 : ¬ (a = u' ∧ b = v') := by
      rintro ⟨rfl, rfl⟩
      exact h (by rw [hp, hq]; exact hblk)
    have h4 : ¬ (a = v' ∧ b = u') := by
      rintro ⟨rfl, rfl⟩
      exact h (by rw [hp, hq]; exact hblk.symm)
    dsimp only [z, δ, ind]
    rw [hext0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    ring
  have hind_sum (s t : V) (p q : I × Bool) :
      (∑ a ∈ univ.filter (fun a => port a = p),
        ∑ b ∈ univ.filter (fun b => port b = q), ind s t a b) =
        if port s = p ∧ port t = q then (1 : ℝ) else 0 := by
    have hstep (a : V) :
        (∑ b ∈ univ.filter (fun b => port b = q), ind s t a b) =
          if a = s ∧ port t = q then (1 : ℝ) else 0 := by
      by_cases ha : a = s
      · simp [ind, ha]
      · simp [ind, ha]
    simp_rw [hstep]
    by_cases ht : port t = q
    · simp [ht]
    · simp [ht]
  have hz_pw : portWeight port z = portWeight port x := by
    funext p q
    unfold portWeight
    by_cases hblk : p.1 = q.1
    · simp [hblk]
    · rw [if_neg hblk, if_neg hblk]
      have hsplit :
          (∑ a ∈ univ.filter (fun a => port a = p),
            ∑ b ∈ univ.filter (fun b => port b = q), z a b) =
            (∑ a ∈ univ.filter (fun a => port a = p),
              ∑ b ∈ univ.filter (fun b => port b = q), externalWeight port x a b) +
            (∑ a ∈ univ.filter (fun a => port a = p),
              ∑ b ∈ univ.filter (fun b => port b = q), δ a b) := by
        simp_rw [z, sum_add_distrib]
      have hext_eq :
          (∑ a ∈ univ.filter (fun a => port a = p),
            ∑ b ∈ univ.filter (fun b => port b = q), externalWeight port x a b) =
            ∑ a ∈ univ.filter (fun a => port a = p),
              ∑ b ∈ univ.filter (fun b => port b = q), x a b := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
        unfold externalWeight
        rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2, if_neg hblk]
      have hδ_sum :
          (∑ a ∈ univ.filter (fun a => port a = p),
            ∑ b ∈ univ.filter (fun b => port b = q), δ a b) = 0 := by
        simp_rw [δ, sum_sub_distrib, sum_add_distrib, hind_sum, hp, hq]
        ring
      rw [hsplit, hext_eq, hδ_sum, add_zero]
  have hzu : z u v = x u v := hrig z hz_symm hz_supp hz_same hz_pw u v h
  have hδuv : δ u v = 0 := by
    have hext_uv : externalWeight port x u v = x u v := by
      simp [externalWeight, h]
    dsimp only [z] at hzu
    rw [hext_uv] at hzu
    linarith
  have hne_uv : ¬ (u = v ∧ v = u) := by
    rintro ⟨huv, _⟩
    exact h (congrArg (fun w => (port w).1) huv)
  have hne_vu' : ¬ (u = v' ∧ v = u') := by
    rintro ⟨huv', _⟩
    have hblk : (port u).1 = (port v).1 := by
      rw [huv', ← hq]
    exact h hblk
  dsimp only [δ, ind] at hδuv
  rw [if_pos ⟨rfl, rfl⟩, if_neg hne_uv, if_neg hne_vu'] at hδuv
  by_cases hres : u = u' ∧ v = v'
  · exact hres
  · rw [if_neg hres] at hδuv
    linarith

#print axioms port_injective_on_edges

end Collision


/-- Show that two nonzero edges between different blocks with the same `legPort` endpoints are equal. -/
lemma external_injective
    {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
    [∀ i, OrderTop (W i)] [∀ i, OrderBot (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {u v u' v' : Σ i, W i}
    (h : u.1 ≠ v.1)
    (hp : legPort u = legPort u')
    (hq : legPort v = legPort v')
    (he : x u v ≠ 0)
    (he' : x u' v' ≠ 0) :
    u = u' ∧ v = v' := by
  refine port_injective_on_edges (legPort (W := W)) hx.1.symm ?_ h hp hq he he'
  intro z hz hz0 hzoff hproj
  refine (external_rigid hx ht hz hz0 hzoff (fun p => by rw [hproj]) ?_).1
  intro S _ _ hcut
  rw [hproj, cutWeight_legPort x S, hcut]

section Weights

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
variable [∀ i, OrderTop (W i)] [∀ i, OrderBot (W i)]
variable {x : (Σ i, W i) → (Σ i, W i) → ℝ}

/-- The table on ports stores each nonzero external weight without change. -/
theorem external_port_weight
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {u v : Σ i, W i} (h : u.1 ≠ v.1) (he : x u v ≠ 0) :
    portWeight legPort x (legPort u) (legPort v) = x u v := by
  rw [portWeight, if_neg (show (legPort u).1 ≠ (legPort v).1 from h)]
  rw [Finset.sum_eq_single_of_mem u (show u ∈ univ.filter (fun a => legPort a = legPort u) from mem_filter.mpr ⟨mem_univ _, rfl⟩)]
  · refine Finset.sum_eq_single_of_mem v (show v ∈ univ.filter (fun a => legPort a = legPort v) from mem_filter.mpr ⟨mem_univ _, rfl⟩) ?_
    intro b hb hbv
    by_contra hne
    exact hbv (external_injective hx ht h rfl (mem_filter.mp hb).2.symm he hne).2.symm
  · intro a ha hau
    refine Finset.sum_eq_zero fun b hb => ?_
    by_contra hne
    exact hau (external_injective hx ht h (mem_filter.mp ha).2.symm
      (mem_filter.mp hb).2.symm he hne).1.symm

/-- The two tables have the same common denominators. -/
theorem port_denominator_iff
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (q : ℕ) :
    (∀ u v, ∃ n : ℤ, (q : ℝ) * x u v = n) ↔
      (∀ p t, ∃ n : ℤ, (q : ℝ) * portWeight legPort x p t = n) := by
  constructor
  · intro h p t
    choose m hm using h
    unfold portWeight
    split_ifs
    · exact ⟨0, by simp⟩
    · refine ⟨∑ a ∈ univ.filter (fun a => legPort a = p),
        ∑ b ∈ univ.filter (fun b => legPort b = t), m a b, ?_⟩
      simp_rw [Finset.mul_sum, hm, Int.cast_sum]
  intro h
  have hf : SubtourFeasible x := hx.1
  let z := externalWeight legPort x
  have hz (a b) : z a b = z b a := by
    by_cases he : a.1 = b.1
    · simp [z, externalWeight, legPort, he]
    · simp [z, externalWeight, legPort, he, Ne.symm he, hf.symm a b]
  have hz0 (a b) (he : x a b = 0) : z a b = 0 := by simp [z, externalWeight, he]
  have hoff (a b) (he : a.1 = b.1) : z a b = 0 := by simp [z, externalWeight, legPort, he]
  have hproj : portWeight legPort z = portWeight legPort x :=
    portWeight_congr_external fun a b hab => if_neg hab
  have hs (S : Finset I) (_ : 2 ≤ S.card) (_ : 2 ≤ Sᶜ.card) (hc : cutWeight x (armUnion W S) = 2) :
      cutWeight (portWeight legPort z) (univ.filter fun p : I × Bool => p.1 ∈ S) = 2 := by
    rw [hproj, cutWeight_legPort x S, hc]
  refine (external_rigid hx ht hz hz0 hoff (fun p => by rw [hproj]) hs).2 q ?_
  intro a b
  by_cases he : a.1 = b.1
  · exact ⟨0, by rw [hoff a b he]; simp⟩
  by_cases hab : x a b = 0
  · exact ⟨0, by rw [hz0 a b hab]; simp⟩
  have hzab : z a b = x a b := if_neg he
  rw [hzab, ← external_port_weight hx ht he hab]
  exact h _ _

end Weights

/-- Each edge between distinct blocks contributes two entries to the support. -/
theorem external_card_le
    {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
    [∀ i, OrderTop (W i)] [∀ i, OrderBot (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {T : Type} [Fintype T]
    (U : T → Finset I)
    (hU : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      cutWeight x (armUnion W S) = 2 → ∃ t, S = U t ∨ S = (U t)ᶜ) :
    ((univ : Finset ((Σ i, W i) × (Σ i, W i))).filter
      (fun e => e.1.1 ≠ e.2.1 ∧ x e.1 e.2 ≠ 0)).card ≤
      2 * ((univ.image (legPort (W := W))).card + Fintype.card T) := by
  refine le_trans ?_ (port_rank hx ht U hU)
  refine Finset.card_le_card_of_injOn (fun e => (legPort e.1, legPort e.2)) ?_ ?_
  · intro e he
    rcases e with ⟨u, v⟩
    simp only [mem_coe, mem_filter, mem_univ, true_and] at he ⊢
    rcases he with ⟨huv, hne⟩
    rwa [external_port_weight hx ht huv hne]
  · intro e₁ he₁ e₂ he₂ hEq
    rcases e₁ with ⟨u, v⟩
    rcases e₂ with ⟨u', v'⟩
    simp only [mem_coe, mem_filter, mem_univ, true_and] at he₁ he₂
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨hu, hv⟩ := external_injective hx ht he₁.1 hEq.1 hEq.2 he₁.2 he₂.2
    exact Prod.ext hu hv

#print axioms external_port_weight
#print axioms port_denominator_iff
#print axioms external_injective
#print axioms external_card_le

end TightChain
