import InsertionHall
import SubdivideArc
import HeavyDemand

/-!
# Insertion of a city in a tour decomposition

A matching selects one edge in each tour.
Each subdivision then restores the required multiplicities near the new city.
-/

namespace FractionalCuts
open Finset TourCertificate
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [Fintype V] in
private theorem subdivision_edge_sum (d : V → V → ℕ) (i j : V)
    (T : Finset V) (hi : i ∈ T) (hj : j ∈ T) :
    (∑ a ∈ T, ∑ b ∈ T, d a b * edgeUse i j a b) = d i j + d j i := by
  simp [edgeUse,mul_add,ite_and,sum_add_distrib,hi,hj]

/-- The inequalities compare each set of demands with its available tours. -/
theorem insert_one_city (hn : 3 ≤ Fintype.card V)
    (P : I → Equiv.Perm V) (hP : ∀ s, (P s).IsCycleOn Set.univ)
    (d : V → V → ℕ)
    (hc : (∑ i, ∑ j, d i j) = Fintype.card I)
    (hh : ∀ S : Finset (V × V), (∑ e ∈ S, d e.1 e.2) ≤
      #(univ.filter fun s => ∃ e ∈ S, permEdge (P s) e.1 e.2 = 1)) :
    ∃ Q : I → Equiv.Perm (Option V), (∀ s, (Q s).IsCycleOn Set.univ) ∧
      (∀ i j, (∑ s, permEdge (Q s) (some i) (some j)) + d i j + d j i =
        ∑ s, permEdge (P s) i j) ∧
      ∀ i, (∑ s, permEdge (Q s) none (some i)) = ∑ j, (d i j + d j i) := by
  obtain ⟨f,hf,ht⟩ := insertion_assignment P d hc hh
  choose Q hQ hold hnew using fun s => exists_subdivided_arc hn (hP s) (hf s)
  refine ⟨Q,hQ,fun i j => ?_,fun i => ?_⟩
  · have h := sum_congr (s₁ := univ) rfl (fun s _ => hold s i j)
    rw [sum_add_distrib,ht (edgeUse i j),subdivision_edge_sum d i j _ (mem_univ _) (mem_univ _)] at h
    rwa [add_assoc]
  · let g (a b : V) : ℕ := (if i = a then 1 else 0) + (if i = b then 1 else 0)
    calc
      _ = ∑ s, g (f s).1 (f s).2 := sum_congr rfl fun s _ => hnew s i
      _ = _ := by
        rw [ht]
        simp [g,mul_add,sum_add_distrib,eq_comm]

/-- A matching gives the initial edge counts after insertion. -/
theorem TripleWeights.pack_heavy_insertion {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 5 ≤ Fintype.card V) (r : V) {q : ℕ} {m : V → V → V → ℕ} (hq : 0 < q)
    (hm : ∀ i j l, 3 * (q:ℝ) * U i j l = m i j l)
    {v a b : V} (ha : used U v a = 2/3) (hb : used U v b = 2/3) (hab : a ≠ b)
    (P : Fin (3*q) → Equiv.Perm (Without v)) (hP : ∀ s, (P s).IsCycleOn Set.univ)
    (hc : ∀ i j, (∑ s, permEdge (P s) i j) = ∑ k, heavyReduced m v a b i j k)
    (hh : ∀ S : Finset (Without v × Without v),
      (∑ e ∈ S, heavyDemand q m v a b e.1 e.2) ≤
        #(univ.filter fun s => ∃ e ∈ S, permEdge (P s) e.1 e.2 = 1)) :
    Packed r q m := by
  let e : Option (Without v) ≃ V := Equiv.optionSubtypeNe v
  have he : Fintype.card (Without v) + 1 = Fintype.card V := by
    simpa only [Fintype.card_option] using Fintype.card_congr e
  obtain ⟨Q,hQ,h1,h2⟩ := insert_one_city (by omega) P hP (heavyDemand q m v a b)
    (by rw [Fintype.card_fin]; exact heavyDemand_total hu hq hm hn ha hb hab) hh
  refine packed_iff_cycles.mpr ⟨fun s => e.permCongr (Q s),fun s => cycle_relabel (hQ s) e,?_⟩
  have hm' := hu.counts hq hm
  have hv : ∀ i, (∑ s, permEdge (Q s) none (some i)) = ∑ k, m v i k :=
    fun i => (h2 i).trans (heavyDemand_incident hu hq hm hn ha hb hab i).symm
  intro i j
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := e.surjective j
  simp only [permEdge_relabel,e]
  cases x <;> cases y
  · haveI : Nontrivial (Option (Without v)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_option]; omega)
    have hz (s) : Q s none ≠ none :=
      (hQ s).apply_ne Set.nontrivial_univ (Set.mem_univ _)
    have hdiag (l) : m v v l = 0 := by rw [hm'.arms,hm'.centers,hm'.diag]
    simp [permEdge,hz,hdiag]
  · simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some]
    exact hv _
  · simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some]
    rename_i i
    simp_rw [permEdge_comm _ _ none,hm'.centers i v]
    exact hv i
  · rename_i i j
    simp only [Equiv.optionSubtypeNe_some]
    have heq := h1 i j
    rw [hc,heavyReduced_edge_count hu hm hn ha hb hab] at heq
    exact Nat.add_right_cancel (Nat.add_right_cancel heq)

#print axioms TripleWeights.pack_heavy_insertion
#print axioms insert_one_city
end
end FractionalCuts
