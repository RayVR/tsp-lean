import PortAssembly

/-!
# Parity of an assembly of two-port pieces

If each piece is even on all edges, the assembly is even on all edges.
In a `combined` state, the sum at the internal terminals is zero in `ZMod 2`.
The root keeps its open parity.
-/

namespace RailBridge.TwoPort
open Finset
variable {I : Type} {V E : I → Type}
  {R : Equiv.Perm (Option I × Bool)} {g : ∀ i, E i → V i × V i}
  {a : ∀ i, Bool → V i}

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
variable {D : Finset (Option I)} {S H : Finset (Option I × Bool)} {T J : ∀ i, Finset (E i)}

omit [DecidableEq I] [∀ i, DecidableEq (E i)] in
theorem assembly_even (R : Equiv.Perm (Option I × Bool)) (a : ∀ i, Bool → V i)
    (he : ∀ i, EvenState (g i) univ) : EvenState (assembly R g a) univ := by
  intro f
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [assembly]
  have hcore : ∑ p : Option I × Bool, (f (terminal a p) + f (terminal a (R p))) = 0 := by
    rw [sum_add_distrib, Equiv.sum_comp R (fun p => f (terminal a p))]
    exact CharTwo.add_self_eq_zero _
  rw [hcore, sum_eq_zero fun i _ => he i (fun v => f (.inr ⟨i, v⟩)), add_zero]

theorem assembly_parity (ho : OpenPair R none D S H)
    (ht : ∀ i, Response (g i) (a i) (decide (some i ∈ D)) (T i) (J i)) (f : Sites V → ZMod 2) :
    (∑ e ∈ combined S T, (f (assembly R g a e).1 + f (assembly R g a e).2)) =
      if decide (none ∈ D) then 0 else f (.inl false) + f (.inl true) := by
  rw [combined_sum S T (fun e => f (assembly R g a e).1 + f (assembly R g a e).2)]
  simp only [assembly]
  rw [factor_parity R S D ho.parity (fun p => f (terminal a p)),
    Finset.compl_eq_univ_sdiff, sdiff_eq_filter, sum_filter, Fintype.sum_option]
  have hpiece :
      (∑ i, ∑ e ∈ T i, (f (.inr ⟨i, (g i e).1⟩) + f (.inr ⟨i, (g i e).2⟩))) =
        ∑ i, if some i ∉ D then f (terminal a (some i, false)) + f (terminal a (some i, true))
          else 0 := by
    apply sum_congr rfl
    intro i _
    rw [(ht i).parity (fun v => f (.inr ⟨i, v⟩))]
    by_cases hi : some i ∈ D <;> simp [hi, terminal]
  rw [hpiece, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  by_cases h0 : none ∈ D <;> simp [h0, terminal]

#print axioms assembly_even
#print axioms assembly_parity

end RailBridge.TwoPort
