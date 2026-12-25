import ConnectedParityCut
import CompactExact

/-!
# Simple bipartite graphs suffice for connected parity cuts

The eight-vertex expansion keeps a distinct edge for each external label.
An Euler circuit gives one cycle on all ports. A cover on the new graph
restricts to the original edge labels with no loss of multiplicity.
-/

namespace RailBridge

open Finset CutParityLaw FractionalCuts

variable {V E F : Type} [Fintype E] [Fintype F] {g : E → V × V} {k : ℕ}

/-- Transport a selection on a simple graph across an equality of
all symmetric edge sums. -/
private theorem cover_of_sums {d : F → V × V}
    (hi : Function.Injective fun p => s((d p).1,(d p).2))
    (hs : ∀ c : V → V → ℕ, (∀ u v, c u v = c v u) →
      (∑ e, c (g e).1 (g e).2) = ∑ p, c (d p).1 (d p).2)
    (h : SimpleCover d k) : SimpleCover g k := by
  classical
  obtain ⟨f,hf,hb,hc⟩ := h
  let edge := fun p => s((d p).1,(d p).2)
  let a (j) := Function.extend edge (f j) (fun _ => 0)
  have ha (j p) : a j (edge p) = f j p := hi.extend_apply _ _ _
  have hz (j) (e) (he : e ∉ Set.range edge) : a j e = 0 :=
    Function.extend_apply' _ _ _ he
  refine ⟨fun j e => a j s((g e).1,(g e).2),?_,?_,fun j z hne => ?_⟩
  · intro j e
    by_cases he : s((g e).1,(g e).2) ∈ Set.range edge
    · obtain ⟨p,hp⟩ := he
      simpa only [← hp,ha] using hf j p
    simp [hz j _ he]
  · intro e
    by_cases he : s((g e).1,(g e).2) ∈ Set.range edge
    · obtain ⟨p,hp⟩ := he
      simpa only [← hp,ha] using hb p
    simp [fun j => hz j _ he]
  let c (u v : V) := if z u ≠ z v then a j s(u,v) else 0
  have heq : crossing g (fun e => a j s((g e).1,(g e).2)) z = crossing d (f j) z := by
    have hsym (u v) : c u v = c v u := by simp only [c,ne_comm,Sym2.eq_swap]
    refine (hs c hsym).trans ?_
    exact sum_congr rfl fun p _ => by simp only [c,show s((d p).1,(d p).2) = edge p from rfl,ha]
  rw [heq]
  exact hc j z hne

omit [Fintype F] in
/-- Contract all internal edges. A cut of the original vertices has
the same selected external edges as its inverse image. -/
theorem SimpleCover.contract {m : ℕ} {t : E → Fin m × Fin m}
    {W D : V → Type} [Fintype V] [∀ v, Fintype (D v)] [∀ v, Nonempty (W v)]
    {d : ∀ v, D v → W v × W v} {a : ∀ v, Fin m → W v}
    (h : SimpleCover (Join.expansion g t W D d a) k) : SimpleCover g k := by
  obtain ⟨f,hf,hb,hc⟩ := h
  refine ⟨fun j e => f j (.inl e),fun j e => hf j _,fun e => hb _,fun j z hz => ?_⟩
  obtain ⟨u,v,hne⟩ := hz
  have h' := hc j (fun w => z w.1)
    ⟨⟨u,Classical.arbitrary _⟩,⟨v,Classical.arbitrary _⟩,hne⟩
  simpa only [crossing,Fintype.sum_sum_type,Join.expansion,Join.external,ne_eq,
    not_true_eq_false,if_false,sum_const_zero,add_zero] using h'

namespace Paired

open Join

variable [Fintype V] [DecidableEq V] [Nonempty V]

/-- One simple bipartite instance covers all multipliers. -/
theorem Quartic.single_cover (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : Equiv.Perm (W × Bool)),
      Fintype.card W = 8 * Fintype.card V ∧
      (∀ p, p.1 ≠ (A p).1) ∧ Function.Injective (fun p => s(p.1,(A p).1)) ∧
      (∃ z : W → Bool, ∀ p, z p.1 ≠ z (A p).1) ∧
      (∀ z : W × Bool → Bool, (∀ p, z p = z (A p)) → ∀ p q, z p = z q) ∧
      (∀ z : W → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p : W × Bool => z p.1 ≠ z (A p).1).card) ∧
      ∀ k, SimpleCover (fun p => (p.1,(A p).1)) k → SimpleCover g k := by
  obtain ⟨R,hR,h4,hback⟩ := hg.rotation_cover hl
  obtain ⟨t,_,hy,hu,hz⟩ := compact_rotation R hR h4
  let d := fun e : V × Bool => (e.1,(R e).1)
  let W := Σ _ : V, CompactVertex
  letI : Nonempty W := ⟨⟨Classical.arbitrary V,compactPort 0⟩⟩
  let G := expansion d t (fun _ => CompactVertex) (fun _ => Fin 14)
    (fun _ => compactEdge) (fun _ => compactPort)
  let y := graphPoint 4 G
  have hd (i j : W) : ∃ l : ℕ, (2 : ℝ) * y i j = l := by
    rcases (show y i j = 0 ∨ y i j = 1 / 2 from hu i j) with h|h
    · exact ⟨0,by norm_num [h]⟩
    exact ⟨1,by norm_num [h]⟩
  obtain ⟨A,hA,hs,hv⟩ := half_support_single_rotation hy hd
  obtain ⟨hc,hi,ha⟩ := rotation_support hy hu (fun i => i.2.2) hz A hA hv
  refine ⟨W,inferInstance,inferInstance,A,?_,hA,hi,⟨fun i => i.2.2,ha⟩,hs,hc,
    fun k h => hback k ?_⟩
  · simp [W,CompactVertex,Fintype.card_sigma,mul_comm]
  suffices SimpleCover G k from this.contract
  apply cover_of_sums hi _ h
  intro c hsym
  have hsym' (u v : W) : (c u v : ℝ) = c v u := by rw [hsym]
  have ho := hv (fun i j => (c i j : ℝ)) hsym'
  rw [graphPoint_cost _ _ _ hsym'] at ho
  change ((2 : ℝ) / (4 : ℕ)) * (∑ e, (c (G e).1 (G e).2 : ℝ)) =
    (∑ p, (c p.1 (A p).1 : ℝ)) / 2 at ho
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_sum]
  norm_num only [Nat.cast_ofNat] at ho
  linarith

#print axioms Quartic.single_cover

end Paired
end RailBridge
