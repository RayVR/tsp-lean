import RailPair

/-!
# Three walks for a unit edge substitution

Each group of three walks needs a choice for each possible parity of the third multiplicity.
The first two walks always use the initial edge an odd number of times.
-/

namespace ChordLift

open Finset FractionalCuts

/-- A permutation puts each even multiplicity in the third row of a group. -/
theorem pair_schedule {k : ℕ} (w : Fin (3*k) → ℕ) (hw : ∀ j, 0 < w j)
    (hb : ∑ j, w j ≤ 4*k) :
    ∃ e : (Fin k × Fin 3) ≃ Fin (3*k), ∀ i j, (j : Fin 3) ≠ 2 → w (e (i,j)) % 2 = 1 := by
  let E : Finset (Fin (3*k)) := univ.filter fun j => w j % 2 = 0
  have hE : E.card ≤ k := by
    have hsum : 3 * k + E.card ≤ ∑ j, w j := by
      calc 3 * k + E.card
        _ = ∑ j : Fin (3*k), (1 + if j ∈ E then 1 else 0) := by
            simp [sum_add_distrib, sum_boole, card_univ, Fintype.card_fin]
        _ ≤ ∑ j : Fin (3*k), w j := sum_le_sum fun j _ => by
            have := hw j
            simp only [E, mem_filter, mem_univ, true_and]
            split_ifs <;> omega
    omega
  have hEc : E.card + Eᶜ.card = 3 * k := by
    rw [card_add_card_compl, Fintype.card_fin]
  obtain ⟨P, hPE, hP⟩ := exists_subset_card_eq (show k - E.card ≤ Eᶜ.card by omega)
  let T : Finset (Fin (3*k)) := E ∪ P
  have hT : T.card = k := by
    rw [card_union_of_disjoint (disjoint_compl_right.mono_right hPE), hP]
    omega
  have hL : Fintype.card {x : Fin k × Fin 3 // x.2 = 2} = k := by
    have hf : (univ.filter fun x : Fin k × Fin 3 => x.2 = 2) = univ ×ˢ {2} := by
      ext ⟨i, j⟩; simp [eq_comm]
    rw [Fintype.card_subtype, hf, card_product, card_univ, Fintype.card_fin, card_singleton, mul_one]
  have hLc : Fintype.card {x : Fin k × Fin 3 // ¬ x.2 = 2} = 2 * k := by
    have h := Fintype.card_subtype_compl (fun x : Fin k × Fin 3 => x.2 = 2)
    simp only [Fintype.card_prod, Fintype.card_fin, hL] at h
    omega
  have hR : Fintype.card {a : Fin (3*k) // a ∈ T} = k := by
    simpa [Fintype.card_coe] using hT
  have hRc : Fintype.card {a : Fin (3*k) // a ∉ T} = 2 * k := by
    have h := Fintype.card_subtype_compl (fun a : Fin (3*k) => a ∈ T)
    simp only [Fintype.card_fin, hR] at h
    omega
  let e1 : {x : Fin k × Fin 3 // x.2 = 2} ≃ {a : Fin (3*k) // a ∈ T} :=
    Fintype.equivOfCardEq (hL.trans hR.symm)
  let e2 : {x : Fin k × Fin 3 // ¬ x.2 = 2} ≃ {a : Fin (3*k) // a ∉ T} :=
    Fintype.equivOfCardEq (hLc.trans hRc.symm)
  let e : (Fin k × Fin 3) ≃ Fin (3*k) :=
    (Equiv.sumCompl (fun x : Fin k × Fin 3 => x.2 = 2)).symm.trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨e, fun i j hj => ?_⟩
  have hnotT : e (i, j) ∉ T := by
    have hval : e (i, j) = (e2 ⟨(i, j), hj⟩).1 := by
      simp [e, Equiv.sumCompl, hj]
    rw [hval]
    exact (e2 ⟨(i, j), hj⟩).2
  have hnotE : e (i, j) ∉ E := fun h => hnotT (subset_union_left h)
  simp only [E, mem_filter, mem_univ, true_and] at hnotE
  omega

#print axioms pair_schedule

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The internal walks on the new vertices have two specified endpoints.
In mode `true`, the third walk has even degrees at the two endpoints. -/
structure ThreeStates (a b : W) (y : W → W → ℝ)
    (t : Bool → Fin 3 → W → W → ℕ) : Prop where
  symm : ∀ d s i j, t d s i j = t d s j i
  diag : ∀ d s i, t d s i i = 0
  connected : ∀ d s (g : W → Bool), (∀ i j, 0 < t d s i j → g i = g j) → ∀ i j, g i = g j
  parity : ∀ d s i, Even ((∑ j, t d s i j) +
    (if i = a ∨ i = b then (if d = true ∧ s = 2 then 0 else 1) else 0))
  bound : ∀ d i j, ((∑ s, t d s i j : ℕ) : ℝ) ≤ 4 * y i j
  unit : ∀ d s i j, y i j = 1 → 0 < t d s i j

variable {V : Type} [Fintype V] [DecidableEq V] {u v : V} {a b : W}
  {x : V → V → ℝ} {y : W → W → ℝ} {k : ℕ} {f : Fin (3*k) → V → V → ℕ}
  {t : Bool → Fin 3 → W → W → ℕ}

/-- Each unit substitution preserves the number of walks and all the edge budgets. -/
theorem Cover.insert_pair (hf : Cover x k f) (hx : SubtourFeasible x) (he : x u v = 1)
    (hab : a ≠ b) (ht : ThreeStates a b y t) : ∃ h, Cover (insertPair u v a b x y) k h := by
  have huv : u ≠ v := by
    intro eq
    rw [eq,hx.diag_zero] at he
    norm_num at he
  have hb : ∑ j, f j u v ≤ 4*k := by
    have h := hf.bound u v
    rw [he,mul_one] at h
    exact_mod_cast h
  obtain ⟨e,ho⟩ := pair_schedule (fun j => f j u v) (fun j => hf.unit j u v he) hb
  let d (i : Fin k) := decide (f (e (i,2)) u v % 2 = 0)
  let z (j : Fin (3*k)) := t (d (e.symm j).1) (e.symm j).2
  have hz (p q) : ((∑ j, z j p q : ℕ) : ℝ) ≤ 4 * k * y p q := by
    rw [← Equiv.sum_comp e (fun j => z j p q),Fintype.sum_prod_type]
    simp only [z,Equiv.symm_apply_apply,Nat.cast_sum]
    have h := sum_le_sum (s := univ) fun i _ => ht.bound (d i) p q
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    simp only [Nat.cast_sum] at h
    exact h.trans_eq (by ring)
  refine ⟨fun j => insertPair u v a b (f j) (z j), ?_, ?_, ?_, ?_⟩
  · intro j
    exact insertPair_symm (hf.symm j) (ht.symm _ _)
  · intro j
    apply hf.pair_cut hx huv he hab j _ (ht.symm _ _) (ht.diag _ _) (ht.connected _ _)
    intro p
    obtain ⟨⟨i,s⟩,rfl⟩ := e.surjective j
    simp only [z,Equiv.symm_apply_apply]
    have hh := ht.parity (d i) s p
    by_cases h : p = a ∨ p = b
    · simp only [if_pos h,Nat.even_iff] at hh ⊢
      by_cases hs : s = 2
      · subst s
        simp only [d,decide_eq_true_eq,and_true] at hh ⊢
        split at hh <;> omega
      simp only [hs,and_false,if_false] at hh
      have h1 := ho i s hs
      omega
    simpa only [if_neg h] using hh
  · rintro (p|p) (q|q) <;> simp only [insertPair]
    · split
      · simp
      exact hf.bound _ _
    · split
      · exact hf.bound _ _
      simp
    · split
      · exact hf.bound _ _
      simp
    exact hz p q
  · rintro j (p|p) (q|q) <;> simp only [insertPair]
    · split
      · simp
      exact hf.unit _ _ _
    · split
      · exact hf.unit _ _ _
      simp
    · split
      · exact hf.unit _ _ _
      simp
    exact ht.unit _ _ _ _

#print axioms Cover.insert_pair

end ChordLift
