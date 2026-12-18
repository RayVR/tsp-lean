import ConnectedLayers
import HeavyStar
import TripleFactors

/-!
# Consecutive triples of a circular order

Each group of three consecutive cities contributes a triangle.
Together they supply two copies of the cycle and one copy of its square.
If each edge of the cycle has weight two thirds, these triangles are necessary.
-/

namespace FractionalCuts

open Finset Equiv.Perm
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def cycleBit (a b : V) : ℕ := if a = b then 1 else 0

private def windowStarts (P : Equiv.Perm V) (A : Finset V) : Finset V :=
  A.filter fun v => P v ∈ A ∧ (P ^ 2) v ∈ A

omit [DecidableEq V] in
private theorem exists_cycle_exit (P : Equiv.Perm V) (hP : P.IsCycleOn Set.univ)
    {A : Finset V} (hA : A.Nonempty) (hp : A ≠ univ) :
    ∃ a ∈ A, P a ∉ A := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha⟩ := hA
  have hpw (n : ℕ) : (P ^ n) a ∈ A := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact h _ ih
  have hcycle : P.IsCycleOn (↑(univ : Finset V) : Set V) := by simpa using hP
  have hall (b : V) : b ∈ A := by
    obtain ⟨n, _, hn⟩ := hcycle.exists_pow_eq (mem_univ a) (mem_univ b)
    rw [← hn]
    exact hpw n
  exact hp (eq_univ_of_forall hall)

private theorem windowStarts_card_le (P : Equiv.Perm V)
    (hP : P.IsCycleOn Set.univ) (A : Finset V)
    (hcard : 2 ≤ A.card) (hp : A ≠ univ) :
    (windowStarts P A).card ≤ A.card - 2 := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, haP⟩ := exists_cycle_exit P hP hA hp
  let b := P.symm a
  have hba : P b = a := by simp [b]
  have hab : b ≠ a := by
    intro h
    have hfix : P a = a := (congrArg P h.symm).trans hba
    exact haP (by simpa [hfix] using ha)
  have haW : a ∉ windowStarts P A := by
    simp [windowStarts, ha, haP]
  have hsub : windowStarts P A ⊆ A := filter_subset _ _
  have htwo : ∃ d, d ∈ A ∧ d ∉ windowStarts P A ∧ d ≠ a := by
    by_cases hb : b ∈ A
    · refine ⟨b, hb, ?_, hab⟩
      simp only [windowStarts, mem_filter, hb, true_and]
      intro h
      exact haP (by simpa [pow_two, b] using h.2)
    · have hAe : (A.erase a).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro he
        have hsingle : A = {a} := by
          apply eq_singleton_iff_unique_mem.mpr
          refine ⟨ha, ?_⟩
          intro c hc
          by_cases hca : c = a
          · exact hca
          · have hm : c ∈ A.erase a := mem_erase.mpr ⟨hca, hc⟩
            rw [he] at hm
            exact (not_mem_empty c hm).elim
        rw [hsingle] at hcard
        simp at hcard
      have hproper : A.erase a ≠ univ := by
        intro h
        have hm : a ∈ A.erase a := by rw [h]; exact mem_univ a
        exact (mem_erase.mp hm).1 rfl
      obtain ⟨d, hd, hdP⟩ := exists_cycle_exit P hP hAe hproper
      have hdA := (mem_erase.mp hd).2
      have hda := (mem_erase.mp hd).1
      have hdPA : P d ∉ A := by
        intro hPA
        have hPda : P d = a := by
          by_cases hne : P d = a
          · exact hne
          · exact (hdP (mem_erase.mpr ⟨hne, hPA⟩)).elim
        have hdb : d = b := by
          apply P.injective
          rw [hPda, hba]
        exact hb (hdb ▸ hdA)
      refine ⟨d, hdA, ?_, hda⟩
      simp [windowStarts, hdA, hdPA]
  obtain ⟨d, hdA, hdW, hda⟩ := htwo
  have hpair : ({a, d} : Finset V) ⊆ A \ windowStarts P A := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_sdiff.mpr ⟨ha, haW⟩
    · exact mem_sdiff.mpr ⟨hdA, hdW⟩
  have htwo_le : 2 ≤ (A \ windowStarts P A).card := by
    simpa [hda, Ne.symm hda] using card_le_card hpair
  rw [card_sdiff hsub] at htwo_le
  omega

/-- Multiplicity of an ordered triple in the three-city cyclic windows. -/
def cycleWindowMultiplicity (P : Equiv.Perm V) (a b c : V) : ℕ :=
  ∑ v, (
    cycleBit a v * cycleBit b (P v) * cycleBit c ((P ^ 2) v) +
    cycleBit a v * cycleBit b ((P ^ 2) v) * cycleBit c (P v) +
    cycleBit a (P v) * cycleBit b v * cycleBit c ((P ^ 2) v) +
    cycleBit a (P v) * cycleBit b ((P ^ 2) v) * cycleBit c v +
    cycleBit a ((P ^ 2) v) * cycleBit b v * cycleBit c (P v) +
    cycleBit a ((P ^ 2) v) * cycleBit b (P v) * cycleBit c v)

omit [DecidableEq V] in
private theorem cycle_vertices_ne (hn : 3 ≤ Fintype.card V)
    (P : Equiv.Perm V) (hP : P.IsCycleOn Set.univ) (v : V) :
    v ≠ P v ∧ v ≠ (P ^ 2) v ∧ P v ≠ (P ^ 2) v := by
  have hcycle : P.IsCycleOn (↑(univ : Finset V) : Set V) := by simpa using hP
  have hnontrivial : (Set.univ : Set V).Nontrivial := by
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact Set.nontrivial_univ
  have hvP : P v ≠ v := hP.apply_ne hnontrivial (Set.mem_univ v)
  have hvP2 : (P ^ 2) v ≠ v := by
    intro he
    have hdvd : Fintype.card V ∣ 2 :=
      (hcycle.pow_apply_eq (mem_univ v)).mp he
    exact (not_le_of_gt hn) (Nat.le_of_dvd (by norm_num) hdvd)
  have hPP : (P ^ 2) v ≠ P v := by
    simpa [pow_two] using hP.apply_ne hnontrivial (Set.mem_univ (P v))
  exact ⟨Ne.symm hvP, Ne.symm hvP2, Ne.symm hPP⟩

private theorem cycleWindow_arms (P : Equiv.Perm V) (a b c : V) :
    cycleWindowMultiplicity P a b c = cycleWindowMultiplicity P a c b := by
  unfold cycleWindowMultiplicity
  apply sum_congr rfl
  intro v _
  ring

private theorem cycleWindow_centers (P : Equiv.Perm V) (a b c : V) :
    cycleWindowMultiplicity P a b c = cycleWindowMultiplicity P b a c := by
  unfold cycleWindowMultiplicity
  apply sum_congr rfl
  intro v _
  ring

private theorem cycleWindow_diag (hn : 3 ≤ Fintype.card V)
    (P : Equiv.Perm V) (hP : P.IsCycleOn Set.univ) (a b : V) :
    cycleWindowMultiplicity P a b b = 0 := by
  unfold cycleWindowMultiplicity
  apply sum_eq_zero
  intro v _
  obtain ⟨hvP, hvP2, hPP⟩ := cycle_vertices_ne hn P hP v
  by_cases hbv : b = v <;> by_cases hbP : b = P v <;>
    by_cases hbP2 : b = (P ^ 2) v <;>
    simp_all [cycleBit]

private theorem cycleWindow_degree (P : Equiv.Perm V) (a : V) :
    ∑ b, ∑ c, cycleWindowMultiplicity P a b c = 6 := by
  have hcard (Q : Equiv.Perm V) : (univ.filter fun x => a = Q x).card = 1 := by
    have heq : univ.filter (fun x => a = Q x) = {Q.symm a} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        calc
          x = Q.symm (Q x) := (Q.symm_apply_apply x).symm
          _ = Q.symm a := congrArg Q.symm h.symm
      · rintro rfl
        simp
    rw [heq]
    simp
  unfold cycleWindowMultiplicity
  conv_lhs =>
    enter [2, b]
    rw [sum_comm]
  rw [sum_comm]
  simp [cycleBit, sum_add_distrib, eq_comm, hcard]

omit [Fintype V] in
private theorem sum_cycleBits (A : Finset V) (u v w : V) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A,
      cycleBit a u * cycleBit b v * cycleBit c w) =
      if u ∈ A ∧ v ∈ A ∧ w ∈ A then 1 else 0 := by
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;>
    simp_all [cycleBit, eq_comm]

private theorem cycleWindow_internal (P : Equiv.Perm V) (A : Finset V) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, cycleWindowMultiplicity P a b c) =
      6 * (windowStarts P A).card := by
  unfold cycleWindowMultiplicity
  conv_lhs =>
    enter [2, a, 2, b]
    rw [sum_comm]
  conv_lhs =>
    enter [2, a]
    rw [sum_comm]
  rw [sum_comm]
  simp_rw [sum_add_distrib, sum_cycleBits]
  rw [windowStarts, card_filter]
  simp only [and_comm, and_left_comm, and_assoc]
  have hrestrict :
      (∑ x, if x ∈ A ∧ P x ∈ A ∧ (P ^ 2) x ∈ A then 1 else 0) =
        ∑ x ∈ A, if P x ∈ A ∧ (P ^ 2) x ∈ A then 1 else 0 := by
    calc
      _ = ∑ x, if x ∈ A then
          (if P x ∈ A ∧ (P ^ 2) x ∈ A then 1 else 0) else 0 := by
            apply sum_congr rfl
            intro x _
            by_cases hx : x ∈ A <;> simp [hx]
      _ = _ := by
        rw [← sum_filter]
        simp
  rw [hrestrict]
  ring

/-- Cyclic windows satisfy all integer triple constraints at denominator one. -/
theorem cycleWindow_counts (hn : 3 ≤ Fintype.card V) (P : Equiv.Perm V)
    (hP : P.IsCycleOn Set.univ) :
    TripleCounts 1 (cycleWindowMultiplicity P) := by
  refine ⟨by norm_num, cycleWindow_arms P, cycleWindow_centers P,
    cycleWindow_diag hn P hP, cycleWindow_degree P, ?_⟩
  intro A hA hp
  rw [cycleWindow_internal]
  have hle := windowStarts_card_le P hP A hA hp
  omega

private theorem sum_cycleBits_perm (Q R : Equiv.Perm V) (i j : V) :
    (∑ v, cycleBit i (Q v) * cycleBit j (R v)) =
      if R (Q.symm i) = j then 1 else 0 := by
  rw [← Equiv.sum_comp Q.symm
    (fun v => cycleBit i (Q v) * cycleBit j (R v))]
  rw [sum_eq_single i]
  · simp [cycleBit, eq_comm]
  · intro x _ hxi
    simp [cycleBit, hxi, Ne.symm hxi]
  · intro hi
    exact (hi (mem_univ i)).elim

private theorem sum_perm_indicator (Q R : Equiv.Perm V) (i j : V) :
    (∑ x, if j = R x then if i = Q x then 1 else 0 else 0) =
      if R (Q.symm i) = j then 1 else 0 := by
  simpa [cycleBit, eq_comm] using sum_cycleBits_perm Q R i j

/-- The projected edge count has two cycle copies and one square copy. -/
theorem cycleWindow_edge_count (P : Equiv.Perm V) (i j : V) :
    (∑ c, cycleWindowMultiplicity P i j c) =
      2 * permEdge P i j + permEdge (P ^ 2) i j := by
  unfold cycleWindowMultiplicity permEdge
  rw [sum_comm]
  simp only [sum_add_distrib]
  simp [cycleBit, eq_comm]
  have h1 : (∑ x, if j = P x then if i = x then 1 else 0 else 0) =
      if P i = j then 1 else 0 := by
    simpa using sum_perm_indicator (Equiv.refl V) P i j
  have h2 : (∑ x, if j = (P ^ 2) x then if i = x then 1 else 0 else 0) =
      if (P ^ 2) i = j then 1 else 0 := by
    simpa using sum_perm_indicator (Equiv.refl V) (P ^ 2) i j
  have h4 : (∑ x, if j = (P ^ 2) x then if i = P x then 1 else 0 else 0) =
      if P i = j then 1 else 0 := by
    calc
      _ = if (P ^ 2) (P.symm i) = j then 1 else 0 :=
        sum_perm_indicator P (P ^ 2) i j
      _ = _ := by simp [pow_two, Equiv.Perm.mul_apply]
  have h6 : (∑ x, if j = P x then if i = (P ^ 2) x then 1 else 0 else 0) =
      if P j = i then 1 else 0 := by
    calc
      _ = ∑ x, if i = (P ^ 2) x then if j = P x then 1 else 0 else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hix : i = (P ^ 2) x <;> by_cases hjx : j = P x <;>
          simp [hix, hjx]
      _ = _ := by
        calc
          _ = if (P ^ 2) (P.symm j) = i then 1 else 0 :=
            sum_perm_indicator P (P ^ 2) j i
          _ = _ := by simp [pow_two, Equiv.Perm.mul_apply]
  rw [h1, h2, h4, h6]
  simp only [pow_two, Equiv.Perm.mul_apply]
  simp only [eq_comm]
  omega

omit [DecidableEq V] in
/-- Two comparable triple tensors with equal degrees must be equal. -/
theorem TripleWeights.eq_of_le {T U : V → V → V → ℝ} (ht : TripleWeights T)
    (hu : TripleWeights U) (hle : ∀ i j k, T i j k ≤ U i j k) : T = U := by
  have he (i j : V) : used T i j = used U i j :=
    (sum_eq_sum_iff_of_le (s := univ) (f := used T i) (g := used U i)
      (fun b _ => sum_le_sum fun c _ => hle i b c)).mp
        ((ht.degree i).trans (hu.degree i).symm) j (mem_univ j)
  funext i j k
  exact (sum_eq_sum_iff_of_le (s := univ) (fun b _ => hle i j b)).mp
    (he i j) k (mem_univ k)

private theorem windows_le_on {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 4 ≤ Fintype.card V) (P : Equiv.Perm V) (hP : P.IsCycleOn Set.univ)
    (S : Finset V) (hh : ∀ v ∈ S, used U v (P v) = 2/3)
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    (cycleWindowMultiplicity P a b c : ℝ) / 3 ≤ U a b c := by
  let T : V → V → V → ℝ := fun a b c => (cycleWindowMultiplicity P a b c : ℝ) / 3
  have h3 : 3 ≤ Fintype.card V := by omega
  have ht : TripleWeights T := by
    simpa [T] using (cycleWindow_counts h3 P hP).weights
  change T a b c ≤ _
  by_cases h : T a b c = 0
  · rw [h]
    exact hu.nonneg _ _ _
  have hab : a ≠ b := by
    rintro rfl
    exact h (by rw [ht.arms,ht.centers,ht.diag])
  have hac : a ≠ c := by
    rintro rfl
    exact h (by rw [ht.centers,ht.diag])
  have hbc : b ≠ c := by
    rintro rfl
    exact h (ht.diag _ _)
  let A : Finset V := {a,b,c}
  have hA : A.card = 3 := by simp [A,hab,hac,hbc]
  have hproper : A ≠ univ := by
    intro he
    have := congrArg Finset.card he
    rw [hA,card_univ] at this
    omega
  have heT : tripleMass T A = 6 * T a b c :=
    tripleMass_three ht.arms ht.centers ht.diag hab hac hbc
  have hstart : (windowStarts P A).Nonempty := by
    have hpos : 0 < tripleMass T A := heT.symm ▸
      mul_pos (by norm_num) (lt_of_le_of_ne (ht.nonneg a b c) (Ne.symm h))
    simp only [tripleMass,T,← sum_div,← Nat.cast_sum,cycleWindow_internal] at hpos
    apply card_pos.mp
    by_contra! hno
    rw [Nat.eq_zero_of_le_zero hno] at hpos
    norm_num at hpos
  obtain ⟨i,hi⟩ := hstart
  obtain ⟨h1,h2,h3'⟩ := cycle_vertices_ne h3 P hP i
  have heA : A = {i,P i,(P^2) i} := by
    obtain ⟨hi,hj,hk⟩ := mem_filter.mp hi
    symm
    apply eq_of_subset_of_card_le
    · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hi (And.intro hj hk)
    · simp [hA,h1,h2,h3']
  have hsub : A ⊆ S := by
    simp only [A,insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,hb,hc⟩
  rw [heA] at hsub
  have hleft : used U (P i) i = 2/3 :=
    (hu.symmetric _ _).trans (hh i (hsub (by simp)))
  have hright : used U (P i) ((P^2) i) = 2/3 := by simpa [pow_two] using hh (P i) (hsub (by simp))
  have hc : U i (P i) ((P^2) i) = 1/3 :=
    (hu.centers _ _ _).trans (hu.heavy_pair hn hleft hright h2).1
  have heU : tripleMass U A = 2 := by
    rw [heA,tripleMass_three hu.arms hu.centers hu.diag h1 h2 h3',hc]
    norm_num
  have hmax := ht.sparse A (by omega) hproper
  rw [heT,hA] at hmax
  rw [show tripleMass U A = 6 * U a b c from
    tripleMass_three hu.arms hu.centers hu.diag hab hac hbc] at heU
  norm_num at hmax
  linarith

/-- A path through all cities with edge weights two thirds closes at the same weight. -/
theorem heavy_cycle_completion {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 4 ≤ Fintype.card V) (P : Equiv.Perm V) (hP : P.IsCycleOn Set.univ)
    (a : V) (hh : ∀ v, v ≠ a → used U v (P v) = 2/3) :
    ∀ v, used U v (P v) = 2/3 := by
  intro v
  by_cases e : v = a
  · subst v
    have h3 : 3 ≤ Fintype.card V := by omega
    have hab := (cycle_vertices_ne h3 P hP a).1
    let T : V → V → V → ℝ := fun i j l => (cycleWindowMultiplicity P i j l : ℝ) / 3
    have ht : TripleWeights T := by
      simpa [T] using (cycleWindow_counts h3 P hP).weights
    let S := (univ.erase a).erase (P a)
    have hs : tripleMass T S ≤ tripleMass U S :=
      sum_le_sum fun _ hi => sum_le_sum fun _ hj => sum_le_sum fun _ hl =>
        windows_le_on hu hn P hP S
          (fun w hw => hh w (mem_erase.mp (mem_erase.mp hw).2).1) hi hj hl
    have hT : 2/3 ≤ used T a (P a) := by
      have hc : 2 ≤ ∑ l, cycleWindowMultiplicity P a (P a) l := by
        rw [cycleWindow_edge_count,permEdge,if_pos rfl]
        omega
      simp only [used,T,← sum_div,← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
    unfold S at hs
    rw [ht.mass_erase_pair hab,hu.mass_erase_pair hab] at hs
    exact le_antisymm (hu.edge_bound hn a (P a)) (by linarith)
  exact hh v e

/-- If each cycle edge has weight two thirds, only one tensor is possible. -/
theorem forced_cycle_windows {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 4 ≤ Fintype.card V) (P : Equiv.Perm V) (hP : P.IsCycleOn Set.univ)
    (hh : ∀ v, used U v (P v) = 2/3) :
    U = fun a b c => (cycleWindowMultiplicity P a b c : ℝ) / 3 := by
  have ht : TripleWeights (fun a b c => (cycleWindowMultiplicity P a b c : ℝ) / 3) := by
    simpa using (cycleWindow_counts (by omega) P hP).weights
  exact (ht.eq_of_le hu fun a b c =>
    windows_le_on hu hn P hP univ (fun i _ => hh i)
      (mem_univ a) (mem_univ b) (mem_univ c)).symm

#print axioms heavy_cycle_completion
#print axioms cycleWindow_counts
#print axioms cycleWindow_edge_count
#print axioms forced_cycle_windows

end
end FractionalCuts
