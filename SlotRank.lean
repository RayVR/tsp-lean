import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Slot rank bound

Each directed edge has an opposite edge and a slot.
Each used slot has a minimum of two edges.
If each symmetric edge weight with zero slot sums is zero, then each used slot has two edges.
-/

namespace TightChain

open Finset

/-- Each used slot has two edges if each symmetric edge weight with zero slot sums is zero. -/
theorem slot_rank {E P : Type} [Fintype E] [Fintype P] [DecidableEq P] (rev : E → E) (slot : E → P)
    (hi : Function.Involutive rev) (hn : ∀ e, rev e ≠ e)
    (hpair : ∀ e, ∃ g, g ≠ e ∧ slot g = slot e)
    (hrigid : ∀ d : E → ℝ, (∀ e, d (rev e) = d e) →
      (∀ p : P, ∑ e : E, (if slot e = p then d e else 0) = 0) → ∀ e, d e = 0) :
    ∀ e, (Finset.univ.filter (fun g : E => slot g = slot e)).card = 2 := by
  letI : DecidableEq E := Classical.decEq E
  let f : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let R : Finset E := Finset.univ.filter fun e : E => f e < f (rev e)
  have hmemR (e : E) : e ∈ R ↔ f e < f (rev e) := by
    simp [R]
  have hrev_not {e : E} (he : e ∈ R) : rev e ∉ R := by
    rw [hmemR] at he ⊢
    rw [hi e]
    exact lt_asymm he
  have hrev_mem {e : E} (he : e ∉ R) : rev e ∈ R := by
    rw [hmemR] at he ⊢
    rw [hi e]
    have hne : f (rev e) ≠ f e := fun h => hn e (f.injective h)
    exact lt_of_le_of_ne (le_of_not_gt he) hne
  have hcardE : Fintype.card E = 2 * R.card := by
    have hunion : (Finset.univ : Finset E) = R ∪ R.image rev := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff]
      by_cases he : e ∈ R
      · exact Or.inl he
      · exact Or.inr ⟨rev e, hrev_mem he, hi e⟩
    have hdisj : Disjoint R (R.image rev) := by
      rw [Finset.disjoint_left]
      intro e he hrim
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hrim
      exact hrev_not hg he
    calc
      Fintype.card E = (Finset.univ : Finset E).card := rfl
      _ = (R ∪ R.image rev).card := by rw [hunion]
      _ = R.card + (R.image rev).card := Finset.card_union_of_disjoint hdisj
      _ = R.card + R.card := by rw [Finset.card_image_of_injective R hi.injective]
      _ = 2 * R.card := by rw [two_mul]
  let U : Finset P := Finset.univ.image slot
  let symExtend (w : ↑R → ℝ) (e : E) : ℝ :=
    if he : e ∈ R then w ⟨e, he⟩ else w ⟨rev e, hrev_mem he⟩
  have hsymm (w : ↑R → ℝ) (e : E) : symExtend w (rev e) = symExtend w e := by
    by_cases he : e ∈ R
    · have hre : rev e ∉ R := hrev_not he
      simp only [symExtend, dif_pos he, dif_neg hre]
      congr 1
      exact Subtype.ext (hi e)
    · have hre : rev e ∈ R := hrev_mem he
      simp only [symExtend, dif_neg he, dif_pos hre]
  have hadd (w z : ↑R → ℝ) (e : E) :
      symExtend (w + z) e = symExtend w e + symExtend z e := by
    by_cases he : e ∈ R <;> simp [symExtend, he]
  have hsmul (c : ℝ) (w : ↑R → ℝ) (e : E) :
      symExtend (c • w) e = c * symExtend w e := by
    by_cases he : e ∈ R <;> simp [symExtend, he]
  let Phi : (↑R → ℝ) →ₗ[ℝ] (↑U → ℝ) :=
    { toFun := fun w p => ∑ e : E, if slot e = p.1 then symExtend w e else 0
      map_add' := by
        intro w z
        funext p
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs
        · exact hadd w z e
        · simp
      map_smul' := by
        intro c w
        funext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs
        · exact hsmul c w e
        · simp }
  have hPhi : Function.Injective Phi := by
    intro w z hwz
    let d : E → ℝ := symExtend (w - z)
    have hdsymm : ∀ e, d (rev e) = d e := hsymm (w - z)
    have hdsum : ∀ p : P, ∑ e : E, (if slot e = p then d e else 0) = 0 := by
      intro p
      by_cases hp : p ∈ U
      · have h0 : Phi (w - z) = 0 := by
          rw [map_sub, hwz, sub_self]
        exact congrFun h0 ⟨p, hp⟩
      · apply Finset.sum_eq_zero
        intro e _
        have hne : slot e ≠ p := fun heq =>
          hp (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, heq⟩)
        simp [hne]
    have hzero : ∀ e, d e = 0 := hrigid d hdsymm hdsum
    funext r
    have hr := hzero r.1
    simp only [d, symExtend, dif_pos r.2, Pi.sub_apply] at hr
    exact sub_eq_zero.mp hr
  have hrank : R.card ≤ U.card := by
    have hle := LinearMap.finrank_le_finrank_of_injective hPhi
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hle
    exact hle
  have hcard_le : Fintype.card E ≤ 2 * U.card := by
    omega
  have hfiber_sum :
      ∑ p ∈ U, (Finset.univ.filter (fun g : E => slot g = p)).card = Fintype.card E := by
    symm
    exact Finset.card_eq_sum_card_fiberwise (f := slot) (s := Finset.univ) (t := U)
      fun e _ => Finset.mem_image_of_mem slot (Finset.mem_univ e)
  have hfiber_ge : ∀ p ∈ U, 2 ≤ (Finset.univ.filter (fun g : E => slot g = p)).card := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨g, hge, hslot⟩ := hpair e
    have hsub : ({e, g} : Finset E) ⊆ Finset.univ.filter (fun x : E => slot x = slot e) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · rfl
      · exact hslot
    have hpair_card : ({e, g} : Finset E).card = 2 := Finset.card_pair hge.symm
    calc
      2 = ({e, g} : Finset E).card := hpair_card.symm
      _ ≤ (Finset.univ.filter (fun x : E => slot x = slot e)).card := Finset.card_le_card hsub
  intro e
  have heU : slot e ∈ U := Finset.mem_image_of_mem slot (Finset.mem_univ e)
  have hge : 2 ≤ (Finset.univ.filter (fun g : E => slot g = slot e)).card :=
    hfiber_ge (slot e) heU
  by_contra hne
  have hgt : 2 < (Finset.univ.filter (fun g : E => slot g = slot e)).card :=
    lt_of_le_of_ne hge (Ne.symm hne)
  have hsum_lt :
      ∑ _p ∈ U, 2 < ∑ p ∈ U, (Finset.univ.filter (fun g : E => slot g = p)).card :=
    Finset.sum_lt_sum hfiber_ge ⟨slot e, heU, hgt⟩
  rw [Finset.sum_const, smul_eq_mul, mul_comm, hfiber_sum] at hsum_lt
  omega

#print axioms slot_rank

end TightChain
