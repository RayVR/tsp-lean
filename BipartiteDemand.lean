import RailDemand

/-!
# Specified pairs from a simple bipartite graph

A coloring on the larger graph projects to the initial edges. The two partition
bounds survive the projection. Each bound also limits the probability of
agreement on the two edges at the first port of each label.
-/

namespace RailBridge.Subdivision
open Finset Paired
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {n : ℕ} {R : Equiv.Perm (I × Bool)}

/-- An unmarked law on the simple bipartite graph gives a law on the initial graph.
It keeps the probabilities and gives a bound on each specified pair. -/
theorem force_pairs (hn : 2 ≤ n) (hR : ∀ a, a.1 ≠ (R a).1)
    (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun a => f a.1 ≠ f (R a).1).card) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (Q : Equiv.Perm (W × Bool))
        (j : I × Bool → W × Bool),
      Fintype.card W = 8 * (Fintype.card I * (n+1)) ∧
      (∀ e, e.1 ≠ (Q e).1) ∧ Function.Injective (fun e => s(e.1,(Q e).1)) ∧
      (∃ z : W → Bool, ∀ e, z e.1 ≠ z (Q e).1) ∧
      (∀ f : W → Bool, PathSubtour.Nonconstant f →
        4 ≤ (univ.filter fun e => f e.1 ≠ f (Q e).1).card) ∧
      Function.Injective j ∧
      ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (x : Ω → W × Bool → Bool),
        (∀ w, 0 ≤ p w) → (∀ w, Parity (fun e => (e.1,(Q e).1)) (x w)) →
        let y := fun w => x w ∘ j
        let A := fun i => ∑ w, if y w (i,false) = y w (R.symm (i,false)) then p w else 0
        (∀ w, Parity (fun a => (a.1,(R a).1)) (y w)) ∧
        (ColorRank (fun e => (e.1,(Q e).1)) p x →
          ColorRank (fun a => (a.1,(R a).1)) p y ∧
          ∀ i, ((n:ℝ)-2) * A i ≤ (n-1)/3) ∧
        (∀ b : ℝ, PartitionBounds (fun _ e => (e.1,(Q e).1))
          (fun a : Ω × Bool => color (x a.1) a.2) (fun a => p a.1) (fun _ => b) →
          PartitionBounds (fun _ a => (a.1,(R a).1))
            (fun a : Ω × Bool => color (y a.1) a.2) (fun a => p a.1) (fun _ => b) ∧
          ∀ i, ((n:ℝ)-2) * A i ≤ 2*n*b) := by
  obtain ⟨W,hW,dW,Q,π,j,hc,hQ,hi,hb,hcut,hπ,hj,he,hall⟩ := bipartite_rails hn hR h4
  let g (e : W × Bool) := (e.1,(Q e).1)
  let d (a : I × Bool) := (a.1,(R a).1)
  let k : I × Bool → (I × Bool) ⊕ (I × Fin n × Bool) := Sum.inl
  have hk : Function.Injective k := Sum.inl_injective
  have honto : Function.Surjective (Prod.fst : City I n → I) := fun i => ⟨(i,0),rfl⟩
  have hends (a) :
      s((doubleRail R n (k a)).1.1,(doubleRail R n (k a)).2.1) = s((d a).1,(d a).2) := rfl
  have hcov (e) : (doubleRail R n e).1.1 = (doubleRail R n e).2.1 ∨ ∃ a, k a = e := by
    cases e with
    | inl a => exact Or.inr ⟨a,rfl⟩
    | inr a => exact Or.inl rfl
  refine ⟨W,hW,dW,Q,j ∘ k,hc,hQ,hi,hb,hcut,hj.comp hk,?_⟩
  intro Ω _ p x hp hx
  let X := fun w => x w ∘ j
  have hX (w) : Parity (doubleRail R n) (X w) :=
    Parity.project (π := π) (g := g) (d := doubleRail R n) hj he hall (hx w)
  refine ⟨fun w => Parity.project (π := Prod.fst) (d := d)
    (g := doubleRail R n) hk hends hcov (hX w), ?_, ?_⟩
  · intro hr
    have h : ColorRank (doubleRail R n) p X := by
      intro α _
      exact ColorRank.project (π := π) (g := g) (d := doubleRail R n) (j := j)
        he hall hπ hr
    refine ⟨?_,rank_agreement hn hp hX h⟩
    intro α _
    exact ColorRank.project (π := Prod.fst) (d := d) (x := X) (p := p)
      (g := doubleRail R n) (j := k) hends hcov honto h
  intro b hr
  have h := project_partitions (π := π) (g := g) (d := doubleRail R n)
    (x := x) (p := p) hj he hall hπ hr
  exact ⟨project_partitions (π := Prod.fst) (d := d) (g := doubleRail R n)
    (x := X) (p := p) hk hends hcov honto h,price_agreement hn hp hX h⟩

#print axioms force_pairs

end
end RailBridge.Subdivision
