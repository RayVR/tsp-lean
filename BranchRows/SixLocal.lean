import BranchRows.SixSamples

/-!
# Repair frequencies in a block and at its six ports
-/

namespace RailBridge.Branch.Generic
open Finset Paired Uniform
open scoped Classical
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {a : B × Hub ≃ E × Bool}

/-- Cells use the local repair. Only the root block can also mark a link. -/
def localFix (R : B → TableInk (FourBits × Fin 3)) (r : B) (i : Sample a) :
    Finset ((B × Cell) ⊕ E) :=
  univ.filter fun e => match e with
    | .inl (b,j) => (R b).fix (choiceAt i b) j = true
    | .inr d => ∃ v, (a (r,v)).1 = d ∧ (R r).leadFix (choiceAt i r) v = true

theorem localFix_subset (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (R : B → TableInk (FourBits × Fin 3)) (r : B) (i : Sample a) :
    localFix R r i ⊆ (univ.image (Sum.inl : B × Cell → (B × Cell) ⊕ E)) ∪
      ((Paired.star (baseSix a) r).image Sum.inr) := by
  rintro (x|d) he
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  obtain ⟨v,hv,_⟩ := (mem_filter.mp he).2
  rw [← baseSix_star hd]
  exact mem_union_right _ (mem_image_of_mem _ (mem_image.mpr ⟨v,mem_univ _,hv⟩))

private theorem card_bound (c n : ℕ) (v : ℝ) (hv : v ≤ 8)
    (h : (c : ℝ) ≤ (n : ℝ) * v / 48) : c ≤ n / 6 := by
  have h' : (c : ℝ) * 6 ≤ n := by
    linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (by exact_mod_cast h')

private theorem tally_bound (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (b : B) (f : FourBits × Fin 3 → Bool)
    (hf : sixLayout.tally f ≤ 2 * sixLayout.scale) (S : Finset (Sample a))
    (hs : ∀ i, i ∈ S → f (choiceAt i b) = true) :
    S.card ≤ Fintype.card (Sample a) / 6 := by
  have he : (∑ m, ((f m).toNat : ℝ)) ≤ 8 := by
    rw [sixLayout.tally_eq] at hf
    change (∑ m, (f m).toNat) ≤ 8 at hf
    exact_mod_cast hf
  have h : (S.card : ℝ) ≤ (Fintype.card (Sample a) : ℝ) * (∑ m, ((f m).toNat : ℝ)) / 48 := by
    rw [← sum_choices hd hc b (fun m => ((f m).toNat : ℝ))]
    calc
      (S.card : ℝ) = ∑ i ∈ S, ((f (choiceAt i b)).toNat : ℝ) := by
        rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => by simp [hs i hi])]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  exact card_bound _ _ _ he h

variable {R : B → TableInk (FourBits × Fin 3)} {r : B} {s : Fin 4}
    {p : B → Hub → Fin 4 → ℝ}

theorem localFix_frequency (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (h : ∀ b, BlockLaw sixLayout (R b) (if b = r then some (false, 0) else none) s (p b))
    (e : (B × Cell) ⊕ E) :
    (univ.filter fun i : Sample a => e ∈ localFix R r i).card ≤
      Fintype.card (Sample a) / 6 := by
  rcases e with ⟨b,j⟩|d
  · refine tally_bound hd hc b _ ((h b).insideCap j) _ ?_
    intro i hi
    exact (mem_filter.mp (mem_filter.mp hi).2).2
  by_cases hx : ∃ v : Hub, (a (r,v)).1 = d
  · obtain ⟨v,rfl⟩ := hx
    refine tally_bound hd hc r _ ((h r).linkCap v) _ ?_
    intro i hi
    obtain ⟨w,hw,hf⟩ := (mem_filter.mp (mem_filter.mp hi).2).2
    rwa [hd r hw] at hf
  have he : (univ.filter fun i : Sample a => Sum.inr d ∈ localFix R r i) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨w,hw,_⟩ := (mem_filter.mp (mem_filter.mp hi).2).2
    exact hx ⟨w,hw⟩
  simp [he]

#print axioms localFix_frequency

end
end RailBridge.Branch.Generic
