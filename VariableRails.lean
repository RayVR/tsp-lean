import SubdivisionPoint

/-!
# Subdivision by different positive lengths

Each label has a path of its own length. The permutation acts on its two ends.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

variable {I : Type}

abbrev VarCity (L : I → ℕ) := Σ i : I, Fin (L i + 1)

def varRails (L : I → ℕ) (i : I) : List (VarCity L) :=
  List.ofFn fun t : Fin (L i + 1) => ⟨i, t⟩

def varTip (L : I → ℕ) (p : I × Bool) : VarCity L :=
  ⟨p.1, if p.2 then Fin.last (L p.1) else 0⟩

@[simp] theorem varRails_length (L : I → ℕ) (i : I) :
    (varRails L i).length = L i + 1 := by simp [varRails]

theorem varRails_cover (L : I → ℕ) (v : VarCity L) : ∃ i, v ∈ varRails L i := by
  exact ⟨v.1, by rw [varRails, List.mem_ofFn']; exact ⟨v.2, rfl⟩⟩

theorem varRails_nodup (L : I → ℕ) (i : I) : (varRails L i).Nodup := by
  rw [varRails, List.nodup_ofFn]
  intro s t h
  exact Fin.ext (congrArg (fun v : VarCity L => v.2.val) h)

theorem varRails_disjoint (L : I → ℕ) (i j : I) (hne : i ≠ j) :
    (varRails L i).Disjoint (varRails L j) := by
  intro v hi hj
  rw [varRails, List.mem_ofFn'] at hi hj
  obtain ⟨s, hs⟩ := hi
  obtain ⟨t, ht⟩ := hj
  exact hne (congrArg Sigma.fst (hs.trans ht.symm))

theorem portCity_varRails {L : I → ℕ} (r : VarCity L) (p : I × Bool) :
    portCity r (varRails L) p = varTip L p := by
  obtain ⟨i, b⟩ := p
  cases b with
  | false => simp [portCity, H, varRails, varTip]
  | true =>
    change (varRails L i).getLast?.getD r = ⟨i, Fin.last (L i)⟩
    rw [List.getLast?_eq_getLast_of_ne_nil (by simp [varRails])]
    simp only [Option.getD_some]
    simpa [varRails] using
      List.getLast_ofFn_succ (fun t : Fin (L i + 1) => (⟨i, t⟩ : VarCity L))

def VarValue [Fintype I] {L : I → ℕ} (r : VarCity L) (R : Equiv.Perm (I × Bool))
    (x : VarCity L → VarCity L → ℝ) : Prop :=
  ∀ c, (∀ u v, c u v = c v u) →
    objective c x = (∑ i, line c (varRails L i)) + portSum r (varRails L) R c / 2

theorem variable_rail_point [Fintype I] [DecidableEq I] [Nonempty I]
    {L : I → ℕ} (hL : ∀ i, 1 ≤ L i) (r : VarCity L)
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card) :
    ∃ x, SubtourFeasible x ∧ VarValue r R x :=
  exists_factor_point r (varRails L) (varRails_nodup L) (varRails_disjoint L)
    (varRails_cover L) (fun i => by rw [varRails_length]; exact Nat.succ_le_succ (hL i)) R hR h4

end RailBridge.Subdivision
