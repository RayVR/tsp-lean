import PathConfigurations

/-!
# Heights and distances in a path configuration
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V I : Type} [DecidableEq V]
variable {B : I → Finset (Finset V)} {p : I → ℕ} {z : V → ℝ}

namespace PathConfiguration
variable (h : PathConfiguration B p z)
include h

theorem piece_count (i : I) : (B i).card = p i + 1 := by
  obtain ⟨e,_⟩ := h.levels i
  simpa using (Fintype.card_congr e).symm

theorem two_pieces (i : I) : 2 ≤ (B i).card := by
  rw [h.piece_count i]
  have := h.positive i
  omega

theorem height_mem (i : I) {v : V} (hv : v ∈ covered (B i)) :
    ∃ j : Fin (p i+1), z v = (j.val : ℝ) / p i := by
  obtain ⟨e,he⟩ := h.levels i
  obtain ⟨A,ha,hv⟩ := mem_biUnion.mp hv
  obtain ⟨j,hj⟩ := e.surjective ⟨A,ha⟩
  exact ⟨j,he j v (by rw [hj]; exact hv)⟩

theorem height_exists (i : I) (j : Fin (p i+1)) :
    ∃ v ∈ covered (B i), z v = (j.val : ℝ) / p i := by
  obtain ⟨e,he⟩ := h.levels i
  obtain ⟨v,hv⟩ := h.nonempty i (e j).val (e j).property
  exact ⟨v,mem_biUnion.mpr ⟨_,(e j).property,hv⟩,he _ _ hv⟩

theorem height_interval (v : V) : z v ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hv : ∃ i, v ∈ covered (B i)
  · obtain ⟨i,hi⟩ := hv
    obtain ⟨j,hj⟩ := h.height_mem i hi
    have hp : 0 < (p i : ℝ) := Nat.cast_pos.mpr (h.positive i)
    rw [hj]
    refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (show j.val ≤ p i by omega)
  push_neg at hv
  rcases h.ends v hv with h0|h0 <;> simp [h0]

theorem spacing (i : I) (a b : V) (hab : apart (B i) a b) :
    1 / (p i : ℝ) ≤ |z a - z b| := by
  obtain ⟨e,he⟩ := h.levels i
  obtain ⟨A,ha,ha'⟩ := mem_biUnion.mp hab.1
  obtain ⟨D,hd,hd'⟩ := mem_biUnion.mp hab.2.1
  obtain ⟨j,hj⟩ := e.surjective ⟨A,ha⟩
  obtain ⟨l,hl⟩ := e.surjective ⟨D,hd⟩
  have hne : j ≠ l := by
    rintro rfl
    have hAD : A = D := congrArg Subtype.val (hj.symm.trans hl)
    exact hab.2.2 ⟨A,ha,ha',hAD.symm ▸ (show b ∈ D from hd')⟩
  rw [he j a (by rw [hj]; exact ha'),he l b (by rw [hl]; exact hd'),← sub_div,
    abs_div,show |(p i : ℝ)| = p i from abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hk : (j.val : ℝ) + 1 ≤ l.val := by exact_mod_cast (show j.val+1 ≤ l.val from hlt)
    exact le_trans (by linarith) (neg_le_abs _)
  · have hk : (l.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show l.val+1 ≤ j.val from hgt)
    exact le_trans (by linarith) (le_abs_self _)

theorem certificate [Fintype V] [Fintype I] [Nontrivial I] :
    ∃ (S : (Σ i : I, Option ↥(B i)) → Finset V) (u : (Σ i : I, Option ↥(B i)) → ℝ),
      OrientedBound S u (blockResidual B (fun i => 1/(p i : ℝ)) (fun a b => |z a - z b|))
        (pathPrice B (fun i => 1/(p i : ℝ)) z) ∧ (∑ j, u j) = pathBase p := by
  obtain ⟨S,u,ho,he⟩ := distance_certificate (d := fun a b => |z a - z b|)
    (w := fun i => 1/(p i : ℝ)) h.pieces h.two_pieces h.nonempty h.columns
    (fun a b => abs_sub_comm _ _) (fun a b c => abs_sub_le _ _ _)
    (fun _ => line_four z _) (fun i => by positivity) h.spacing
  refine ⟨S,u,ho,he.trans (sum_congr rfl ?_)⟩
  intro i _
  rw [h.piece_count]
  push_cast
  have hp : 0 < (p i : ℝ) := Nat.cast_pos.mpr (h.positive i)
  field_simp
  ring

end PathConfiguration

#print axioms PathConfiguration.certificate
end
end FractionalCuts
