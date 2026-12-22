import BlockCuts
import CableStar
import PetersenMatchingSplit

/-!
# No Hamiltonian cycle in the Petersen core

Each degree-two edge set leaves a perfect matching. The complement of the
matching has two components.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch
noncomputable section

private theorem star_edges (p : Port) :
    star (cable incidence) (edgeEnd p) =
      {p.1, (rotor p).1, (rotor (rotor p)).1} := by
  let q := incidence.symm p
  have hp : incidence q = p := incidence.apply_symm_apply p
  have hv : q.1 = edgeEnd p := incidence_symm_city p
  rcases q with ⟨v,j⟩
  dsimp only at hp hv
  subst p
  clear hv
  rw [incidence_city,cable_star incidence_distinct]
  fin_cases j <;> ext e <;>
    simp only [mem_image,mem_univ,true_and,Fin.exists_fin_succ,mem_insert,
      mem_singleton,rotate] <;>
    norm_num <;>
    aesop

private theorem hits_compl (T : Finset Edge) (p : Port) :
    RailBridge.Subdivision.Hits rotor Tᶜ p +
      (T ∩ star (cable incidence) (edgeEnd p)).card = 3 := by
  have h₀ := rotor_ne p
  have h₁ := rotor_ne (rotor p)
  have h₂ : p.1 ≠ (rotor (rotor p)).1 := fun h =>
    rotor_ne (rotor (rotor p)) (by rw [rotor_three]; exact h.symm)
  rw [star_edges]
  have hcard :
      (T ∩ {p.1,(rotor p).1,(rotor (rotor p)).1}).card =
        (if p.1 ∈ T then 1 else 0) +
        (if (rotor p).1 ∈ T then 1 else 0) +
        (if (rotor (rotor p)).1 ∈ T then 1 else 0) := by
    rw [inter_comm,← filter_mem_eq_inter,card_eq_sum_ones,sum_filter]
    rw [sum_insert (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨h₀,h₂⟩)]
    rw [sum_insert (by simpa only [mem_singleton] using h₁),sum_singleton]
    exact (Nat.add_assoc _ _ _).symm
  rw [hcard]
  by_cases hp : p.1 ∈ T <;>
    by_cases hq : (rotor p).1 ∈ T <;>
    by_cases hr : (rotor (rotor p)).1 ∈ T <;>
    simp only [RailBridge.Subdivision.Hits,mem_compl,hp,hq,hr,not_true_eq_false,
      not_false_eq_true,if_true,if_false]

/-- The Petersen core has no connected spanning edge set of degree two. -/
theorem petersen_no_cycle :
    ¬ ∃ T : Finset Edge, Connected (cable incidence) T ∧
      ∀ v, (T ∩ star (cable incidence) v).card = 2 := by
  rintro ⟨T,hT,hdeg⟩
  let D := Tᶜ
  have hD : RailBridge.Subdivision.Matching rotor D := by
    intro p
    have h := hits_compl T p
    rw [hdeg (edgeEnd p)] at h
    exact Nat.add_right_cancel h
  obtain ⟨z,hn,hrot,hout⟩ := Petersen.matching_split_outside hD
  let c : City → Bool := fun v => z (incidence (v,0))
  have hport (p : Port) : z p = c (edgeEnd p) := by
    let q := incidence.symm p
    have hp : incidence q = p := incidence.apply_symm_apply p
    have hv : q.1 = edgeEnd p := incidence_symm_city p
    rcases q with ⟨v,j⟩
    dsimp only at hp hv
    fin_cases j
    · simpa [c,hv] using (congrArg z hp).symm
    · have h := hrot (incidence (v,0))
      rw [rotate] at h
      exact (congrArg z hp).symm.trans (by simpa [c,hv] using h.symm)
    · have h₀ := hrot (incidence (v,0))
      have h₁ := hrot (incidence (v,1))
      simp only [rotate] at h₀ h₁
      norm_num at h₀ h₁
      exact (congrArg z hp).symm.trans
        (by simpa [c,hv] using h₁.symm.trans h₀.symm)
  have hcflat : ∀ e ∈ T, c (cable incidence e).1 = c (cable incidence e).2 := by
    intro e he
    have hout' := hout e (by simpa [D] using he)
    rw [hport (e,false),hport (e,true)] at hout'
    simpa [cable,incidence_symm_city] using hout'
  obtain ⟨p,q,hpq⟩ := hn
  have hcne : c (edgeEnd p) ≠ c (edgeEnd q) := by
    rw [← hport p,← hport q]
    exact hpq
  exact hcne (hT c hcflat (edgeEnd p) (edgeEnd q))

#print axioms petersen_no_cycle
end
end Petersen.Blocks
