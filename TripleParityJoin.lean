import RetargetPath
import ParityTour

/-!
# Three-graph parity partition for one block

An active connected graph and a passive connected graph give three connected graphs on the
same vertex set.
One parity functional equals the parity of the active graph, and the sum of the three
additive functionals is zero.
Each output graph has its target parity, and the total edge cost equals two times the
active cost plus two times the passive cost.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

/-- Select edges in a connected graph to match a given parity on the vertices. -/
theorem subset_parity_exists {V E : Type} [Fintype V] [Fintype E]
    (g : E → V × V)
    (hconn : ∀ f : V → Bool, (∀ e, f (g e).1 = f (g e).2) → ∀ u v, f u = f v)
    (L : (V → ZMod 2) → ZMod 2)
    (hadd : ∀ f g, L (f + g) = L f + L g)
    (hconst : L (fun _ => 1) = 0) :
    ∃ R : Finset E, ∀ f : V → ZMod 2, (∑ e ∈ R, (f (g e).1 + f (g e).2)) = L f := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    let Lhom : (V → ZMod 2) →+ ZMod 2 := AddMonoidHom.mk' L hadd
    have hL0 : L 0 = 0 := Lhom.map_zero
    have hLmul (z : ZMod 2) (h : V → ZMod 2) : L (fun x => z * h x) = z * L h := by
      have hbit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases hbit z with rfl | rfl
      · simpa using hL0
      · simp
    let δ : V → V → ZMod 2 := fun u x => if x = u then 1 else 0
    have hL_eval (f : V → ZMod 2) : L f = ∑ u : V, L (δ u) * f u := by
      have hf : f = ∑ u : V, (fun x => f u * δ u x) := by
        funext x
        simp [δ]
      conv_lhs => rw [hf]
      change Lhom (∑ u : V, fun x => f u * δ u x) = _
      rw [map_sum]
      refine sum_congr rfl fun u _ => ?_
      change L (fun x => f u * δ u x) = L (δ u) * f u
      rw [hLmul, mul_comm]
    have hL_sum : (∑ u : V, L (δ u)) = 0 := by
      have h1 := hL_eval (fun _ => 1)
      simpa [hconst] using h1.symm
    have hP_exists (u : V) : ∃ P : E → ZMod 2, ∀ f : V → ZMod 2,
        (∑ e, P e * (f (g e).1 + f (g e).2)) = f u + f v₀ :=
      boundary_exists g u v₀ (fun f hf => hconn f hf u v₀)
    choose P hP using hP_exists
    let Q : E → ZMod 2 := fun e => ∑ u : V, L (δ u) * P u e
    refine ⟨univ.filter (fun e => Q e = 1), fun f => ?_⟩
    have hQ : (∑ e ∈ univ.filter (fun e => Q e = 1), (f (g e).1 + f (g e).2)) =
        ∑ e, Q e * (f (g e).1 + f (g e).2) := by
      rw [sum_filter]
      refine sum_congr rfl fun e _ => ?_
      have hbit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases hbit (Q e) with h | h <;> simp [h]
    rw [hQ]
    calc
      (∑ e, Q e * (f (g e).1 + f (g e).2))
          = ∑ e, ∑ u : V, L (δ u) * (P u e * (f (g e).1 + f (g e).2)) := by
              refine sum_congr rfl fun e _ => ?_
              simp only [Q, sum_mul, mul_assoc]
      _ = ∑ u : V, L (δ u) * ∑ e, P u e * (f (g e).1 + f (g e).2) := by
              rw [sum_comm]
              refine sum_congr rfl fun u _ => ?_
              rw [mul_sum]
      _ = ∑ u : V, L (δ u) * (f u + f v₀) := by
              refine sum_congr rfl fun u _ => by rw [hP u f]
      _ = (∑ u : V, L (δ u) * f u) + (∑ u : V, L (δ u)) * f v₀ := by
              simp_rw [mul_add, sum_add_distrib, sum_mul]
      _ = L f := by
              rw [hL_sum, zero_mul, add_zero, ← hL_eval f]
  · refine ⟨∅, fun f => ?_⟩
    have hf : f = fun _ => 1 := funext fun v => (hV ⟨v⟩).elim
    simp [hf, hconst]

#print axioms subset_parity_exists

private theorem three_graph_partition_zero {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    (A : E → V × V) (B : F → V × V)
    (hA : ∀ f : V → Bool, (∀ e, f (A e).1 = f (A e).2) → ∀ u v, f u = f v)
    (hB : ∀ f : V → Bool, (∀ e, f (B e).1 = f (B e).2) → ∀ u v, f u = f v)
    (c : V → V → ℝ)
    (D : Fin 3 → (V → ZMod 2) → ZMod 2)
    (hD_add : ∀ i f g, D i (f + g) = D i f + D i g)
    (hD_const : ∀ i, D i (fun _ => 1) = 0)
    (hD_sum : ∀ f, D 0 f + D 1 f + D 2 f = 0)
    (hD0 : ∀ f, D 0 f = ∑ e, (f (A e).1 + f (A e).2)) :
    ∃ (G : Fin 3 → Type) (_ : ∀ i, Fintype (G i)) (T : ∀ i, G i → V × V),
      (∀ i, ∀ f : V → Bool, (∀ e, f (T i e).1 = f (T i e).2) → ∀ u v, f u = f v) ∧
      (∀ i, ∀ f : V → ZMod 2, (∑ e, (f (T i e).1 + f (T i e).2)) = D i f) ∧
      (∑ i, ∑ e, c (T i e).1 (T i e).2) =
        2 * (∑ e, c (A e).1 (A e).2) + 2 * (∑ e, c (B e).1 (B e).2) := by
  classical
  let L : (V → ZMod 2) → ZMod 2 := fun f => D 1 f + ∑ e, (f (B e).1 + f (B e).2)
  have hL_add : ∀ f g, L (f + g) = L f + L g := by
    intro f g
    simp only [L, hD_add 1 f g, Pi.add_apply]
    have hsum :
        (∑ e, (f (B e).1 + g (B e).1 + (f (B e).2 + g (B e).2))) =
          (∑ e, (f (B e).1 + f (B e).2)) + ∑ e, (g (B e).1 + g (B e).2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ => by ac_rfl
    rw [hsum]
    ac_rfl
  have hL_const : L (fun _ => 1) = 0 := by
    simp only [L, hD_const 1, zmod_two_double, sum_const_zero, add_zero]
  obtain ⟨R, hR⟩ := subset_parity_exists A hA L hL_add hL_const
  let G : Fin 3 → Type
    | ⟨0, _⟩ => E
    | ⟨1, _⟩ => F ⊕ R
    | ⟨2, _⟩ => F ⊕ (Rᶜ : Finset E)
  let inst : ∀ i, Fintype (G i)
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
  let T : ∀ i, G i → V × V
    | ⟨0, _⟩ => A
    | ⟨1, _⟩ => Sum.elim B (fun e => A e.1)
    | ⟨2, _⟩ => Sum.elim B (fun e => A e.1)
  refine ⟨G, inst, T, ?_, ?_, ?_⟩
  · intro i f hf
    fin_cases i
    · exact hA f hf
    · exact hB f fun e => hf (.inl e)
    · exact hB f fun e => hf (.inl e)
  · intro i f
    fin_cases i
    · exact (hD0 f).symm
    · change (∑ e : F ⊕ R, (f (Sum.elim B (fun e => A e.1) e).1 +
        f (Sum.elim B (fun e => A e.1) e).2)) = D 1 f
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_coe_sort R (fun e => f (A e).1 + f (A e).2), hR f]
      dsimp only [L]
      calc
        (∑ e, (f (B e).1 + f (B e).2)) + (D 1 f + ∑ e, (f (B e).1 + f (B e).2))
            = D 1 f + ((∑ e, (f (B e).1 + f (B e).2)) + ∑ e, (f (B e).1 + f (B e).2)) := by
                ac_rfl
        _ = D 1 f := by rw [zmod_two_double, add_zero]
    · change (∑ e : F ⊕ (Rᶜ : Finset E), (f (Sum.elim B (fun e => A e.1) e).1 +
        f (Sum.elim B (fun e => A e.1) e).2)) = D 2 f
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_coe_sort (Rᶜ : Finset E) (fun e => f (A e).1 + f (A e).2)]
      have hsplit := sum_add_sum_compl R (fun e => f (A e).1 + f (A e).2)
      have hRc : (∑ e ∈ Rᶜ, (f (A e).1 + f (A e).2)) =
          D 0 f + (D 1 f + ∑ e, (f (B e).1 + f (B e).2)) := by
        calc
          (∑ e ∈ Rᶜ, (f (A e).1 + f (A e).2))
              = (∑ e ∈ R, (f (A e).1 + f (A e).2)) +
                  (∑ e ∈ R, (f (A e).1 + f (A e).2)) +
                  (∑ e ∈ Rᶜ, (f (A e).1 + f (A e).2)) := by
                    rw [zmod_two_double, zero_add]
          _ = (∑ e ∈ R, (f (A e).1 + f (A e).2)) +
                ((∑ e ∈ R, (f (A e).1 + f (A e).2)) +
                  (∑ e ∈ Rᶜ, (f (A e).1 + f (A e).2))) := by ac_rfl
          _ = (∑ e ∈ R, (f (A e).1 + f (A e).2)) + D 0 f := by rw [hsplit, ← hD0 f]
          _ = D 0 f + (D 1 f + ∑ e, (f (B e).1 + f (B e).2)) := by
                rw [hR f, add_comm]
      rw [hRc]
      calc
        (∑ e, (f (B e).1 + f (B e).2)) + (D 0 f + (D 1 f + ∑ e, (f (B e).1 + f (B e).2)))
            = (D 0 f + D 1 f) +
                ((∑ e, (f (B e).1 + f (B e).2)) + ∑ e, (f (B e).1 + f (B e).2)) := by ac_rfl
        _ = D 0 f + D 1 f := by rw [zmod_two_double, add_zero]
        _ = (D 0 f + D 1 f + D 2 f) + D 2 f := by
              rw [add_assoc, zmod_two_double, add_zero]
        _ = D 2 f := by rw [hD_sum f, zero_add]
  · rw [Fin.sum_univ_three]
    change (∑ e : E, c (A e).1 (A e).2) +
        (∑ e : F ⊕ R, c (Sum.elim B (fun e => A e.1) e).1 (Sum.elim B (fun e => A e.1) e).2) +
        (∑ e : F ⊕ (Rᶜ : Finset E),
          c (Sum.elim B (fun e => A e.1) e).1 (Sum.elim B (fun e => A e.1) e).2) =
      2 * (∑ e, c (A e).1 (A e).2) + 2 * (∑ e, c (B e).1 (B e).2)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sum_coe_sort R (fun e => c (A e).1 (A e).2),
      sum_coe_sort (Rᶜ : Finset E) (fun e => c (A e).1 (A e).2)]
    have hRsum := sum_add_sum_compl R (fun e => c (A e).1 (A e).2)
    linarith

/-- Give three connected graphs on `V` from an active connected graph `A` and a passive
connected graph `B`.
The three additive functionals `D` have zero sum, and one functional equals the parity
of `A`.
Each output graph is connected and has parity `D i`.
The total edge cost equals `2` times the cost of `A` plus `2` times the cost of `B`. -/
theorem three_graph_partition {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    (A : E → V × V) (B : F → V × V)
    (hA : ∀ f : V → Bool, (∀ e, f (A e).1 = f (A e).2) → ∀ u v, f u = f v)
    (hB : ∀ f : V → Bool, (∀ e, f (B e).1 = f (B e).2) → ∀ u v, f u = f v)
    (c : V → V → ℝ)
    (D : Fin 3 → (V → ZMod 2) → ZMod 2)
    (hD_add : ∀ i f g, D i (f + g) = D i f + D i g)
    (hD_const : ∀ i, D i (fun _ => 1) = 0)
    (hD_sum : ∀ f, D 0 f + D 1 f + D 2 f = 0)
    (hD_active : ∃ i, ∀ f, D i f = ∑ e, (f (A e).1 + f (A e).2)) :
    ∃ (G : Fin 3 → Type) (_ : ∀ i, Fintype (G i)) (T : ∀ i, G i → V × V),
      (∀ i, ∀ f : V → Bool, (∀ e, f (T i e).1 = f (T i e).2) → ∀ u v, f u = f v) ∧
      (∀ i, ∀ f : V → ZMod 2, (∑ e, (f (T i e).1 + f (T i e).2)) = D i f) ∧
      (∑ i, ∑ e, c (T i e).1 (T i e).2) =
        2 * (∑ e, c (A e).1 (A e).2) + 2 * (∑ e, c (B e).1 (B e).2) := by
  obtain ⟨i₀, hi₀⟩ := hD_active
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  let D' : Fin 3 → (V → ZMod 2) → ZMod 2 := fun j => D (σ j)
  have hD'_add : ∀ j f g, D' j (f + g) = D' j f + D' j g :=
    fun j f g => hD_add (σ j) f g
  have hD'_const : ∀ j, D' j (fun _ => 1) = 0 :=
    fun j => hD_const (σ j)
  have hD'_sum : ∀ f, D' 0 f + D' 1 f + D' 2 f = 0 := by
    intro f
    have h1 : D' 0 f + D' 1 f + D' 2 f = ∑ j : Fin 3, D (σ j) f := by
      rw [Fin.sum_univ_three]
    rw [h1, Equiv.sum_comp σ (fun j => D j f), Fin.sum_univ_three, hD_sum f]
  have hD'_0 : ∀ f, D' 0 f = ∑ e, (f (A e).1 + f (A e).2) := by
    intro f
    simp [D', σ, hi₀ f]
  obtain ⟨G', inst', T', hconn', hpar', hcost'⟩ :=
    three_graph_partition_zero A B hA hB c D' hD'_add hD'_const hD'_sum hD'_0
  refine ⟨fun i => G' (σ.symm i), fun i => inst' (σ.symm i), fun i => T' (σ.symm i),
    ?_, ?_, ?_⟩
  · exact fun i => hconn' (σ.symm i)
  · intro i f
    simpa [D'] using hpar' (σ.symm i) f
  · rw [Equiv.sum_comp σ.symm (fun j => ∑ e : G' j, c (T' j e).1 (T' j e).2)]
    exact hcost'

#print axioms three_graph_partition

end
end RailBridge
