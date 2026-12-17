import ChainLinks
import ThetaBase

/-!
# Geometric bases for terminal chains

Three fixed points provide three links between two copies of the vertex set.
-/

namespace TerminalChains

open Finset OddConditioning FractionalCuts LiftedSubtour

/-- Each dimension `2*p+3` has an involution with three fixed points. -/
theorem exists_three_tip_involution (p : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (τ : V → V),
      Fintype.card V = 2 * p + 3 ∧ Function.Involutive τ ∧ (tips τ univ).card = 3 := by
  let V := (Fin p × Bool) ⊕ Fin 3
  let τ : V → V
    | .inl z => .inl (z.1, !z.2)
    | .inr i => .inr i
  refine ⟨V, inferInstance, inferInstance, τ, ?_, ?_, ?_⟩
  · simp [V]
    omega
  · intro z
    rcases z with z | i
    · rcases z with ⟨j, b⟩
      cases b <;> rfl
    · rfl
  · let R : Finset V := univ.image Sum.inr
    have hR : tips τ univ = R := by
      ext z
      rcases z with z | i
      · rcases z with ⟨j, b⟩
        cases b <;> simp [tips, τ, R] <;>
          (intro h; have hb := congrArg Prod.snd (Sum.inl.inj h); simp at hb)
      · simp [tips, τ, R]
    rw [hR]
    dsimp only [R]
    rw [card_image_of_injective _ Sum.inr_injective, card_univ]
    rfl

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Three fixed points give the endpoint labels and the correct graph charge. -/
theorem geometric_base {τ : V → V} (htips : (tips τ univ).card = 3)
    {h d : ℕ} (hh : 2 ≤ h)
    (M : Finset ((Bool × V) × (Bool × V)) → ℝ) (hM : Signed d M)
    (X : Bool → V → V → ℝ)
    (hsingle : ∀ u v, M {(u, v)} = combined τ X u v) :
    ∃ (lane : Bool × V → Fin 3) (a b : Fin 3 → Bool × V),
      (∀ i, lane (a i) = i ∧ lane (b i) = i ∧
        (if (a i).1 then h else 0) = 0 ∧ (if (b i).1 then h else 0) = h) ∧
      (∀ i, M {(a i, b i)} = 1) ∧
      objective (StretchRails.graphDist h lane (fun u => if u.1 then h else 0))
          (fun u v => M {(u, v)}) =
        Fintype.card (Bool × V) + 3 * ((h - 1 : ℕ) : ℝ) := by
  let T := tips τ univ
  let e : T ≃ Fin 3 := Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans htips)
  let lane : Bool × V → Fin 3 := fun u =>
    if hu : u.2 ∈ T then e ⟨u.2, hu⟩ else 0
  let endpoint := fun (z : Bool) (i : Fin 3) => (z, (e.symm i).val)
  have hlane (z : Bool) (i : Fin 3) : lane (endpoint z i) = i := by
    dsimp [lane, endpoint]
    rw [dif_pos (e.symm i).property]
    exact e.apply_symm_apply i
  have htip (i : Fin 3) : τ (e.symm i).val = (e.symm i).val :=
    (mem_filter.mp (e.symm i).property).2
  have hforced (i : Fin 3) : M {(endpoint false i, endpoint true i)} = 1 := by
    rw [hsingle]
    simp [combined, link, endpoint, htip]
  let side : Bool × V → Bool := Prod.fst
  let x : (Bool × V) → (Bool × V) → ℝ := fun u v => M {(u, v)}
  have hcrossRow (u : Bool × V) :
      (∑ v ∈ univ.filter (fun v => side u ≠ side v), x u v) =
        if τ u.2 = u.2 then 1 else 0 := by
    by_cases ht : τ u.2 = u.2
    · have hmem : link τ u ∈ univ.filter (fun v => side u ≠ side v) := by
        simp [side, link, ht]
      rw [sum_eq_single (link τ u)]
      · simp [x, hsingle, combined, side, link, ht]
      · intro v hv hne
        have hs := (mem_filter.mp hv).2
        simp [x, hsingle, combined, side, hs, Ne.symm hne]
      · intro hnot
        exact (hnot hmem).elim
    · rw [if_neg ht]
      apply sum_eq_zero
      intro v hv
      have hs := (mem_filter.mp hv).2
      have hne : link τ u ≠ v := by
        intro heq
        apply hs
        rw [← heq]
        simp [side, link, ht]
      simp [x, hsingle, combined, side, hs, hne]
  have hcross :
      (∑ u, ∑ v ∈ univ.filter (fun v => side u ≠ side v), x u v) = 6 := by
    simp_rw [hcrossRow]
    rw [Fintype.sum_prod_type]
    simp [tips] at htips ⊢
    norm_num [htips]
  have hbase := hM.base
  have hd (u : Bool × V) : x u u = 0 := by
    simpa [x] using hbase.diag u
  have hr (u : Bool × V) : ∑ v, x u v = 2 := by
    simpa [x] using hbase.row_sum u
  have hvalue := ThetaFrame.graph_base_value_of_cross hh lane side x
    hd hr hcross
  refine ⟨lane, endpoint false, endpoint true, ?_, hforced, ?_⟩
  · intro i
    exact ⟨hlane false i, hlane true i, rfl, rfl⟩
  · exact hvalue

#print axioms exists_three_tip_involution
#print axioms geometric_base

end TerminalChains
