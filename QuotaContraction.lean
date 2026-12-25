import PortQuotas

/-!
# Port counts under contraction of the inserted triangle

The second port of each original label has the same incidences as before.
The exact quota at the insertion label therefore survives contraction.
-/

namespace RailBridge.Subdivision.Insertion

open Finset Equiv LineCore

variable {I : Type} [Fintype I] [DecidableEq I] (r : I) {R : Perm (I × Bool)}
    {M k : ℕ}

theorem kept_port (p : I × Bool) (hp : p ≠ (r,false)) :
    ports r (.inl (some p)) = (Sum.inl p.1,p.2) := by
  simp [ports,hp]

theorem kept_prev (p : I × Bool) (hp : p ≠ (r,false)) :
    (rotation r R).symm (ports r (.inl (some p))) =
      ports r (.inl (some (R.symm p))) := by
  rw [Equiv.symm_apply_eq,long_step,Equiv.apply_symm_apply,if_neg hp]

/-- Contraction keeps the parity at each unchanged port. -/
theorem kept_bit (g : (I ⊕ Bool) × Bool → ℕ) (p : I × Bool) (hp : p ≠ (r,false)) :
    portBit (rotation r R) g (.inl p.1,p.2) =
      portBit R (fun e => g (ports r (.inl (some e)))) p := by
  rw [← kept_port r p hp,portBit,kept_prev r p hp,portBit]

private theorem contract_row (hR : ∀ p, p.1 ≠ (R p).1)
    (g : (I ⊕ Bool) × Bool → ℕ)
    (he : ∀ i, Even (∑ e ∈ incident (rotation r R) i, g e))
    (hc : Connected (fun p => (p.1,(rotation r R p).1)) (univ.filter fun p => 0 < g p)) :
    let f := fun e => g (ports r (.inl (some e)))
    (∀ i, Even (∑ e ∈ incident R i, f e)) ∧
      Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < f p) := by
  have h := (even_load_iff _ (loopless r hR) g).mpr
    ⟨fun i => by rw [rotation_degree (loopless r hR)]; exact he i,hc⟩
  intro f
  have h' : (∀ i, Even (loadDegree (fun p => (p.1,(R p).1)) f i)) ∧
      Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < f p) := by
    apply (even_load_iff _ hR f).mp
    rintro z ⟨i,j,hij⟩
    have hz := h (z ∘ fold r) ⟨.inl i,.inl j,hij⟩
    simp only [Function.comp_apply] at hz
    rw [fold_sum r R (fun q a b => if z a ≠ z b then g q else 0) (by simp)] at hz
    exact hz
  exact ⟨fun i => by rw [← rotation_degree hR]; exact h'.1 i,h'.2⟩

/-- Projection keeps all original port totals and forces equality at r.
It keeps the number of rows and the edge bound in each row. -/
theorem contract_rows (hR : ∀ p, p.1 ≠ (R p).1)
    {g : Fin (3*k) → (I ⊕ Bool) × Bool → ℕ} (h : SplitRows (rotation r R) M g) :
    ∃ f : Fin (3*k) → I × Bool → ℕ, SplitRows R M f ∧ portTotal R f r = 2*k ∧
      ∀ i, portTotal R f i = portTotal (rotation r R) g (.inl i) := by
  let f (j : Fin (3*k)) (p : I × Bool) := g j (ports r (.inl (some p)))
  have hr (j) := contract_row r hR (g j) (h.1 j) (h.2.2.1 j)
  have ht (i : I) : portTotal R f i = portTotal (rotation r R) g (.inl i) := by
    refine sum_congr rfl fun j _ => ?_
    rw [(even_iff_bits hR (f j) i).mp ((hr j).1 i),h.bits (loopless r hR)]
    exact (kept_bit r (g j) (i,true) (by simp)).symm
  refine ⟨f,⟨fun j => (hr j).1,?_,fun j => (hr j).2,
    fun j p => h.2.2.2.1 j _,fun p => h.2.2.2.2 _⟩,?_,ht⟩
  · intro i
    rw [← portTotal_eq hR,ht]
    exact h.quota (loopless r hR) _
  rw [ht]
  exact (triangle_totals r hR h).1

#print axioms contract_rows

end RailBridge.Subdivision.Insertion
