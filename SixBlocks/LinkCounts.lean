import SixBlocks.LinkRepairs
import SixBlocks.ConstantPorts

/-!
# Repair counts for all binary cycles on the links

At most one assignment in sixteen makes all six ports agree.
Exactly one in four misses a specified color on two given links.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank CycleMixture

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    [Nonempty B] {a : B × Hub ≃ E × Bool}

theorem constant_rate (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) (i : B) :
    16 * (univ.filter fun x : ↥(allCycles (baseSix a)) =>
      ∃ b, ∀ w, atPorts a (ink x) i w = b).card ≤ (allCycles (baseSix a)).card := by
  have hs : 5 ≤ (star (baseSix a) i).card := by
    rw [← baseSix_star hd,card_image_of_injective _ (hd i)]
    decide
  obtain ⟨D,hD,hn⟩ := exists_subset_card_eq hs
  let U (b : Bool) := univ.filter fun x : ↥(allCycles (baseSix a)) => ∀ e ∈ D, ink x e ≠ b
  have hc (b) : 32 * (U b).card = (allCycles (baseSix a)).card := by
    have h := ink_pattern (quotient_even a) h6 (baseSix_loopless hd) (D := D) (by omega) b
    rw [hn] at h
    exact h
  have h : (univ.filter fun x : ↥(allCycles (baseSix a)) =>
      ∃ b, ∀ w, atPorts a (ink x) i w = b) ⊆ U true ∪ U false := by
    intro x hx
    obtain ⟨b,hb⟩ := (mem_filter.mp hx).2
    have hm : x ∈ U (!b) := by
      refine mem_filter.mpr ⟨mem_univ _,fun e he => ?_⟩
      have he' := hD he
      rw [← baseSix_star hd] at he'
      obtain ⟨w,_,rfl⟩ := mem_image.mp he'
      exact (hb w).trans_ne (by cases b <;> decide)
    cases b
    · exact mem_union_left _ hm
    exact mem_union_right _ hm
  have h₀ := (card_le_card h).trans (card_union_le _ _)
  have := hc false
  have := hc true
  omega

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {g : E → V × V}

theorem two_misses (he : EvenState g univ)
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (u : Bool → E) (hu : u false ≠ u true) :
    (∑ j : Samples g × Bool, if ∀ t, ink j.1.1 (u t) ≠ j.2 then 1 else 0 : ℕ) =
      12 * (allCycles g).card := by
  have hc (b) : 4 * (∑ x : ↥(allCycles g), if ∀ t, ink x (u t) ≠ b then 1 else 0 : ℕ) =
      (allCycles g).card := by
    have h := ink_pattern he h6 hl (D := {u false,u true}) (by simp [hu]) b
    rw [← card_filter]
    simpa [hu,Bool.forall_bool,and_comm] using h
  have hs (b : Bool) : (∑ j : Samples g, if ∀ t, ink j.1 (u t) ≠ b then 1 else 0 : ℕ) =
      6 * (allCycles g).card := by
    let f (x : ↥(allCycles g)) : ℕ := if ∀ t, ink x (u t) ≠ b then 1 else 0
    change (∑ j : Samples g, f j.1) = _
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      smul_eq_mul,← mul_sum]
    rw [← hc b]
    unfold f
    ring
  rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_bool,hs,hs]
  omega

#print axioms constant_rate
#print axioms two_misses

section

variable {F : Type} [Fintype F] [DecidableEq F]

omit [Fintype F] in
theorem internal_rate (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) (i : B)
    (U : ↥(allCycles (baseSix a)) → (Fin 4 × Bool) × Bool → Finset F)
    (hU : ∀ x e, copies (U x) e ≤ 1 + if ∃ b, ∀ w, atPorts a (ink x) i w = b then 4 else 0)
    (e : F) :
    copies (fun j : Samples (baseSix a) × Bool => U j.1.1 (j.1.2.2,j.2)) e ≤
      15 * (allCycles (baseSix a)).card / 4 := by
  let M (x : ↥(allCycles (baseSix a))) := ∃ b, ∀ w, atPorts a (ink x) i w = b
  have hs : copies (fun j : Samples (baseSix a) × Bool => U j.1.1 (j.1.2.2,j.2)) e =
      3 * ∑ x, copies (U x) e := by
    rw [copies,Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    rw [show 3 * copies (U x) e = ∑ _ : Fin 3, copies (U x) e by simp]
    refine sum_congr rfl fun _ _ => ?_
    simp only [copies,Fintype.sum_prod_type]
  have hm := constant_rate hd h6 i
  have h : (∑ x, copies (U x) e) ≤
      (allCycles (baseSix a)).card + (univ.filter M).card * 4 := by
    refine (sum_le_sum fun x _ => hU x e).trans ?_
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const]
    simp [M]
  rw [hs]
  unfold M at h
  omega

#print axioms internal_rate

end

end
end RailBridge.SixBlock
