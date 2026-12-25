import CompactExact

/-!
# Different budgets on a Hamiltonian cycle and on its complementary squares

A pair of walks can share one copy of each visit edge.
A triple can share two copies of each internal edge.
-/

namespace RailBridge.Join

open Finset Subdivision

private theorem local_allowance {m B : ℕ} (h : m ≤ 2 * B)
    (S : Fin m → Finset (Fin 4)) (hS : ∀ j, Even (S j).card) :
    ∃ f : Fin m → Fin 14 → ℕ,
      (∀ j v, Odd (loadDegree compactEdge (f j) v) ↔
        ∃ p ∈ S j, compactPort p = v) ∧
      (∀ j, Connected compactEdge (univ.filter fun e => 0 < f j e)) ∧
      ∀ e, (∑ j, f j e) ≤ if visitStep e then B else max B (2 * m - 2 * B) := by
  let r := 2 * m - 3 * B
  let σ : Fin (m - 2 * r) ⊕ (Fin r × Fin 2) ≃ Fin m :=
    Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨a,ha,hc,ht⟩ := compact_loads (m := m - 2 * r) (B := B - r) (by omega)
    (fun j => S (σ (.inl j))) (fun _ => hS _)
  choose b hb hd hu using fun i : Fin r =>
    compact_two_parities (fun j => S (σ (.inr (i,j)))) (fun _ => hS _)
  let f := fun j => Sum.elim a (fun p => b p.1 p.2) (σ.symm j)
  have hl (j) : f (σ (.inl j)) = a j := by simp [f]
  have hr (i j) : f (σ (.inr (i,j))) = b i j := by simp [f]
  refine ⟨f,?_,?_,?_⟩
  · intro j
    obtain ⟨i | ⟨u,v⟩,rfl⟩ := σ.surjective j
    · rw [hl]
      exact ha i
    rw [hr]
    exact hb u v
  · intro j
    obtain ⟨i | ⟨u,v⟩,rfl⟩ := σ.surjective j
    · rw [hl]
      exact hc i
    rw [hr]
    exact hd u v
  intro e
  rw [← σ.sum_comp (fun i => f i e), Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hl,hr]
  have hp := sum_le_sum (s := univ) (fun i _ => hu i e)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hp
  have ha' := ht e
  split
  · rename_i he
    rw [if_pos he,mul_one] at hp
    omega
  · rename_i he
    rw [if_neg he] at hp
    omega

/-- Allow more uses of the square edges if the budget on the original edges is small.
The projection preserves the feasibility of the given number of walks. -/
theorem expanded_allowance {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {m B : ℕ} (h : m ≤ 2 * B)
    (g : E → V × V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (t : E → Fin 4 × Fin 4) :
    let G := expansion g t (fun _ => CompactVertex) (fun _ => Fin 14)
      (fun _ => compactEdge) (fun _ => compactPort)
    let visit := Sum.elim (fun _ : E => true) (fun p : (Σ _ : V, Fin 14) => visitStep p.2)
    (∀ e, (G e).1 ≠ (G e).2) →
    ((∃ a : Fin m → E → ℕ, (∀ e, ∑ j, a j e ≤ B) ∧
        ∀ j, (∀ v, Even (loadDegree g (a j) v)) ∧
          Connected g (univ.filter fun e => 0 < a j e)) ↔
      ∃ f : Fin m → E ⊕ (Σ _ : V, Fin 14) → ℕ,
        (∀ e, (∑ j, f j e) ≤ if visit e then B else max B (2 * m - 2 * B)) ∧
        ∀ j z, PathSubtour.Nonconstant z →
          let n := ∑ e, if z (G e).1 ≠ z (G e).2 then f j e else 0
          2 ≤ n ∧ Even n) := by
  intro G visit hG
  constructor
  · rintro ⟨a,ha,he⟩
    choose S hS hglue using fun j =>
      region_parity g (a j) (he j).1 (he j).2 t compactEdge compactPort compact_port_injective
    choose b hb hc hlim using fun v =>
      local_allowance h (fun j => S j v) (fun j => hS j v)
    refine ⟨fun j => Sum.elim (a j) (fun e => b e.1 j e.2), ?_, ?_⟩
    · rintro (e | ⟨v,e⟩)
      · exact ha e
      exact hlim v e
    intro j
    exact (even_load_iff G hG _).mpr
      (hglue j (fun v => b v j) (fun v => hc v j) (fun v => hb v j))
  rintro ⟨f,hf,hc⟩
  refine ⟨fun j e => f j (.inl e),fun e => hf (.inl e),fun j => (even_load_iff g hg _).mp ?_⟩
  intro z hz
  obtain ⟨u,v,hne⟩ := hz
  have hz' : PathSubtour.Nonconstant (fun w : (Σ _ : V, CompactVertex) => z w.1) :=
    ⟨⟨u,compactPort 0⟩,⟨v,compactPort 0⟩,hne⟩
  simpa only [G,Fintype.sum_sum_type,expansion,external,ne_eq,not_true_eq_false,
    if_false,sum_const_zero,add_zero] using hc j _ hz'

#print axioms expanded_allowance

end RailBridge.Join
