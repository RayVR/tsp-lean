import CompactThreeParities
import CompactCircuits
import RegionParity
import UniformWalkLift
import SingleRotation
import RotationSupport

/-!
# A bipartite expansion that preserves all walk counts

Group the walks in threes at each vertex. Each group can connect the eight new
vertices and restore even degrees with at most two copies of each internal edge.
-/

namespace RailBridge.Join

open Finset FractionalCuts Subdivision

private theorem compact_groups {k : ℕ} (S : Fin (3 * k) → Finset (Fin 4))
    (hS : ∀ j, Even (S j).card) :
    ∃ f : Fin (3 * k) → Fin 14 → ℕ,
      (∀ j v, Odd (loadDegree compactEdge (f j) v) ↔
        ∃ p ∈ S j, compactPort p = v) ∧
      (∀ j, Connected compactEdge (univ.filter fun e ↦ 0 < f j e)) ∧
      ∀ e, (∑ j, f j e) ≤ 2 * k := by
  let σ : Fin 3 × Fin k ≃ Fin (3 * k) := finProdFinEquiv
  choose a ha hc hb using fun i : Fin k =>
    compact_three_parities (fun u => S (σ (u,i))) (fun u => hS _)
  let f := fun j => a (σ.symm j).2 (σ.symm j).1
  have hf (u i) : f (σ (u,i)) = a i u := by simp [f]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro j v
    obtain ⟨⟨u,i⟩,rfl⟩ := σ.surjective j
    rw [hf]
    exact ha i u v
  · intro j
    exact hc _ _
  intro e
  rw [← σ.sum_comp (fun j => f j e), Fintype.sum_prod_type, sum_comm]
  simp_rw [hf]
  exact (sum_le_sum (s := univ) (fun i _ => hb i e)).trans_eq (by simp [mul_comm])

theorem compact_loads {m B : ℕ} (h : 2 * m ≤ 3 * B)
    (S : Fin m → Finset (Fin 4)) (hS : ∀ j, Even (S j).card) :
    ∃ f : Fin m → Fin 14 → ℕ,
      (∀ j v, Odd (loadDegree compactEdge (f j) v) ↔
        ∃ p ∈ S j, compactPort p = v) ∧
      (∀ j, Connected compactEdge (univ.filter fun e ↦ 0 < f j e)) ∧
      ∀ e, (∑ j, f j e) ≤ B := by
  let σ : Fin (3 * (m / 3)) ⊕ Fin (m % 3) ≃ Fin m :=
    Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨a,ha,hc,ht⟩ := compact_groups
    (fun i => S (σ (.inl i))) (fun i => hS _)
  choose b hb hd hu using fun i => compact_one_parity (S (σ (.inr i))) (hS _)
  let f := fun j => Sum.elim a b (σ.symm j)
  have hl (i) : f (σ (.inl i)) = a i := by simp [f]
  have hr (i) : f (σ (.inr i)) = b i := by simp [f]
  refine ⟨f,?_,?_,?_⟩
  · intro j
    obtain ⟨i | i,rfl⟩ := σ.surjective j
    · rw [hl]
      exact ha i
    rw [hr]
    exact hb i
  · intro j
    obtain ⟨i | i,rfl⟩ := σ.surjective j
    · simp only [hl]
      exact hc i
    simp only [hr]
    exact hd i
  intro e
  rw [← σ.sum_comp (fun i => f i e), Fintype.sum_sum_type]
  simp only [hl,hr]
  have hleft := ht e
  have hright : (∑ i, b i e) ≤ m % 3 := calc
    _ ≤ ∑ _i : Fin (m % 3), (1 : ℕ) := sum_le_sum fun i _ => hu i e
    _ = _ := by simp
  omega

/-- The expansion has a Hamiltonian cycle and a complement of squares.
It preserves each count at or above the four-thirds budget. -/
theorem compact_walk_iff {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hden : ∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (p : W → V)
      (y : W → W → ℝ) (z : W → Bool),
      Fintype.card W = 8 * Fintype.card V ∧
      Function.Surjective p ∧ SubtourFeasible y ∧
      (∀ i j, y i j = 0 ∨ y i j = 1 / 2) ∧
      (∀ i j, z i = z j → y i j = 0) ∧
      (∃ (H S : Equiv.Perm W) (a : W → Fin 4),
        (∀ f : W → Bool, (∀ u, f u = f (H u)) → ∀ u v, f u = f v) ∧
        (∀ u, S (S (S (S u))) = u ∧ S (S u) ≠ u) ∧
        (∀ u, a (H u) = a u + 1 ∧ a (S u) = a u + 1 ∧
          p (S u) = p u ∧ (a u ≠ 3 → p (H u) = p u)) ∧
        ∀ c, (∀ i j, c i j = c j i) →
          objective c y = (∑ u, (c u (H u) + c u (S u))) / 2) ∧
      (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        objective (fun i j => c (p i) (p j)) y = objective c x) ∧
      ∀ m B : ℕ, 2 * m ≤ 3 * B → (WalkPacking y m (2 * B) ↔ WalkPacking x m (2 * B)) := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨R,hR,hs,hv⟩ := half_support_single_rotation hx hden
  obtain ⟨t,ht,hG,hy,hu,hz⟩ := compact_rotation R hR (rotation_cut hx R hv)
  let d := fun e : V × Bool => (e.1,(R e).1)
  let W := Σ _ : V, CompactVertex
  let p : W → V := Sigma.fst
  let G := expansion d t (fun _ ↦ CompactVertex) (fun _ ↦ Fin 14)
    (fun _ ↦ compactEdge) (fun _ ↦ compactPort)
  let y := graphPoint 4 G
  have hp : Function.Surjective p := fun v => ⟨⟨v,compactPort 0⟩,rfl⟩
  have hyg (c : W → W → ℝ) (hs : ∀ u v, c u v = c v u) :
      objective c y = (∑ e, c (G e).1 (G e).2) / 2 := by
    rw [graphPoint_cost 4 G c hs]
    norm_num
    ring
  have hcost (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (hz : ∀ i, c i i = 0) :
      objective (fun i j => c (p i) (p j)) y = objective c x := by
    rw [hyg _ (fun _ _ => hs _ _), hv c hs]
    simp only [G,p,d,Fintype.sum_sum_type,Fintype.sum_sigma,expansion,external,
      Sum.elim_inl,Sum.elim_inr,hz,sum_const_zero,add_zero]
  obtain ⟨H,S,a,hH,hS,ha,hHS⟩ := compact_circuits hs ht
  refine ⟨W, inferInstance, inferInstance, p, y, (fun w => w.2.2),
    by simp [W,CompactVertex]; ring, hp,hy,hu,hz,⟨H,S,a,hH,hS,ha,?_⟩,hcost,?_⟩
  · intro c hc
    exact (hyg c hc).trans (congrArg (· / 2) (hHS (fun _ => c) (fun _ => hc)))
  intro m B hbudget
  refine ⟨walk_contract_of_cost hx hy p hp hcost, ?_⟩
  intro hw
  obtain ⟨a,ha,he⟩ := (half_edge_loads hx d hR hv).mp hw
  choose S hS hglue using fun j =>
    region_parity d (a j) (he j).1 (he j).2 t compactEdge compactPort compact_port_injective
  choose b hb hc hlim using fun v =>
    compact_loads hbudget (fun j => S j v) (fun j => hS j v)
  apply (half_edge_loads (x := y) hy G hG hyg).mpr
  refine ⟨fun j => Sum.elim (a j) (fun e => b e.1 j e.2), ?_, ?_⟩
  · rintro (e | ⟨v,e⟩)
    · exact ha e
    exact hlim v e
  intro j
  exact hglue j (fun v => b v j) (fun v => hc v j) (fun v => hb v j)

#print axioms compact_walk_iff

end RailBridge.Join
