import IndependentPorts
import SparseChoice
import OddNeighbors
import DistantSigns

/-!
# Regular systems of parity equations

There are three sets of variables and sixteen sets of equations.
In each pair of sets, a permutation assigns one variable to each equation.
The union bound gives a system with many odd neighbors for all small sets of equations.
-/

namespace XorExpansion
open Finset

abbrev Var (n : ℕ) := Fin 3 × Fin n
abbrev Eqn (n : ℕ) := Fin 16 × Fin n
abbrev Ports (n : ℕ) := (Fin 3 × Fin 16) → Equiv.Perm (Fin n)

variable {n : ℕ}

def port (P : Ports n) (i : Eqn n) (t : Fin 3) : Var n := (t,P (t,i.1) i.2)

def row (P : Ports n) (i : Eqn n) : Finset (Var n) := univ.image (port P i)

theorem port_inj (P : Ports n) (i : Eqn n) : Function.Injective (port P i) :=
  fun _ _ h => congrArg Prod.fst h

theorem row_card (P : Ports n) (i : Eqn n) : (row P i).card = 3 := by
  rw [row,card_image_of_injective _ (port_inj P i)]
  simp

/-- In each set of equations a given variable occurs in one equation only. -/
theorem port_fiber (P : Ports n) (v : Var n) (a : Fin 16) (j : Fin n) :
    v ∈ row P (a,j) ↔ j = (P (v.1,a)).symm v.2 := by
  rcases v with ⟨t,w⟩
  simp [row,port,Equiv.eq_symm_apply]

private def failures (n s : ℕ) : Finset (Ports n) :=
  ((univ : Finset (Eqn n)).powersetCard s).biUnion fun S =>
    ((univ : Finset (Var n)).powersetCard (7*s/4)).biUnion fun T =>
      univ.filter fun P => ∀ i ∈ S, ∀ t : Fin 3, port P i t ∈ T

private theorem failure_bound [NeZero n] {s : ℕ} (hs : 0 < s) (hsmall : 2^65*s ≤ n) :
    ((failures n s).card:ℝ) ≤ Fintype.card (Ports n) * (1/4:ℝ)^s := by
  let U := (univ : Finset (Eqn n)).powersetCard s
  let V := (univ : Finset (Var n)).powersetCard (7*s/4)
  let G := fun (S : Finset (Eqn n)) (T : Finset (Var n)) =>
    univ.filter fun P : Ports n => ∀ i ∈ S, ∀ t : Fin 3, port P i t ∈ T
  have hc : (failures n s).card ≤ ∑ S ∈ U, ∑ T ∈ V, (G S T).card :=
    card_biUnion_le.trans (sum_le_sum fun S _ => card_biUnion_le)
  let M : ℝ := Fintype.card (Ports n)
  have h (S : Finset (Eqn n)) (hS : S ∈ U) (T : Finset (Var n)) (hT : T ∈ V) :
      ((G S T).card:ℝ) ≤ M * (((7*s/4:ℕ):ℝ)/n)^(3*s) := by
    simpa only [(mem_powersetCard.mp hS).2,(mem_powersetCard.mp hT).2] using
      independent_ports S T
  have hU : U.card = Nat.choose (16*n) s := by simp [U,Eqn,Fintype.card_prod]
  have hV : V.card = Nat.choose (3*n) (7*s/4) := by simp [V,Var,Fintype.card_prod]
  calc
    _ ≤ ∑ S ∈ U, ∑ T ∈ V, ((G S T).card:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _ ∈ U, ∑ _ ∈ V, M * (((7*s/4:ℕ):ℝ)/n)^(3*s) :=
      sum_le_sum fun S hS => sum_le_sum fun T hT => h S hS T hT
    _ = M * ((Nat.choose (16*n) s:ℝ) * (Nat.choose (3*n) (7*s/4):ℝ) *
          (((7*s/4:ℕ):ℝ)/n)^(3*s)) := by
      simp only [sum_const,nsmul_eq_mul,hU,hV]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sparse_choice hs hsmall) (Nat.cast_nonneg _)

private theorem avoid_failures [NeZero n] :
    ∃ P : Ports n, ∀ s, 0 < s → 2^65*s ≤ n → P ∉ failures n s := by
  let k := n/2^65
  let bad := (range k).biUnion (fun j => failures n (j+1))
  let M : ℝ := Fintype.card (Ports n)
  have hM : 0 < M := by dsimp [M]; positivity
  have hgeom : (∑ j ∈ range k, (1/4:ℝ)^(j+1)) < 1 := by
    simp_rw [pow_succ]
    rw [← sum_mul,geom_sum_eq (by norm_num : (1/4:ℝ) ≠ 1)]
    norm_num
    linarith [show 0 ≤ (1/4:ℝ)^k by positivity]
  have hcard : (bad.card:ℝ) < M := by
    calc
      _ ≤ ∑ j ∈ range k, ((failures n (j+1)).card:ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range k) (t := fun j => failures n (j+1)))
      _ ≤ ∑ j ∈ range k, M*(1/4:ℝ)^(j+1) := by
        refine sum_le_sum fun j hj => failure_bound (by omega) ?_
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by positivity)).mp (mem_range.mp hj)
      _ < M := by rw [← mul_sum]; exact (mul_lt_mul_of_pos_left hgeom hM).trans_eq (mul_one M)
  have hn : ¬ (univ : Finset (Ports n)) ⊆ bad := by
    intro h
    have hf : Fintype.card (Ports n) ≤ bad.card := by simpa using card_le_card h
    exact (not_le_of_gt hcard) (Nat.cast_le.mpr hf)
  obtain ⟨P,_,hp⟩ := not_subset.mp hn
  refine ⟨P,fun s hs hsmall hbad => hp ?_⟩
  have hle : s ≤ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  exact mem_biUnion.mpr ⟨s-1,mem_range.mpr (by omega),by simpa [Nat.sub_add_cancel hs]⟩

/-- All small sets of equations have a linear number of variables of odd multiplicity. -/
theorem regular_expansion (n : ℕ) [NeZero n] :
    ∃ P : Ports n, ∀ S : Finset (Eqn n), 2^65*S.card ≤ n →
      S.card ≤ 2*((S.biUnion (row P)).filter
        (fun v => Odd (S.filter (fun i => v ∈ row P i)).card)).card := by
  obtain ⟨P,hP⟩ := avoid_failures (n := n)
  refine ⟨P,fun S hs => odd_neighbors _ (row_card P) S ?_⟩
  by_contra! h
  let s := S.card
  have hm : 7*s/4 ≤ (univ : Finset (Var n)).card := by
    simp [s,Var,Fintype.card_prod]
    omega
  obtain ⟨T,hT,_,hc⟩ := exists_subsuperset_card_eq
    (subset_univ (S.biUnion (row P))) (show _ ≤ 7*s/4 by dsimp [s]; omega) hm
  refine hP s (by dsimp [s]; omega) hs (mem_biUnion.mpr
    ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_biUnion.mpr
    ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩)
  intro i hi t
  exact hT (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_univ t)⟩)

#print axioms regular_expansion

end XorExpansion
