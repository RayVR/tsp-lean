import RootedClusters
import BinaryLength

/-!
# Two bits for a laminar family

Each proper nonempty cluster must have a nonzero sum.
A prescribed sum on the full set may still be zero.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V : Type} [DecidableEq V]

private theorem split_value (a : Bool → 𝔽) :
    ∃ b c : Bool → 𝔽, b ≠ 0 ∧ c ≠ 0 ∧ b + c = a := by
  let x (i : Bool) : 𝔽 := if i then 0 else 1
  let y (i : Bool) : 𝔽 := if i then 1 else 0
  have hx : x ≠ 0 := fun h => by simpa [x] using congrFun h false
  have hy : y ≠ 0 := fun h => by simpa [y] using congrFun h true
  have hne : x ≠ y := fun h => by simpa [x,y] using congrFun h false
  obtain ⟨b,hb,hba⟩ : ∃ b : Bool → 𝔽, b ≠ 0 ∧ b ≠ a := by
    by_cases h : x = a
    · exact ⟨y,hy,h ▸ hne.symm⟩
    exact ⟨x,hx,h⟩
  exact ⟨b,a - b,hb,sub_ne_zero.mpr hba.symm,add_sub_cancel _ _⟩

/-- A prescribed sum can pass to two nonempty parts with a nonzero sum on each. -/
theorem laminar_labels {F : Finset (Finset V)} (hl : RootedClusters.Laminar F)
    (hf : ∀ A ∈ F, A.Nonempty) (U : Finset V) (hu : U.Nonempty)
    (a : Bool → 𝔽) (ha : U ∈ F → a ≠ 0) :
    ∃ d : V → Bool → 𝔽, (∑ v ∈ U, d v) = a ∧
      ∀ A ∈ F, A ⊆ U → (∑ v ∈ A, d v) ≠ 0 := by
  induction U using Finset.strongInductionOn generalizing a with
  | _ U ih =>
    let P := F.filter fun S => S ⊂ U
    by_cases hp : P.Nonempty
    · obtain ⟨S,hs,hmax⟩ := exists_max_image P card hp
      obtain ⟨hsF,hsU⟩ := mem_filter.mp hs
      have hS := hf S hsF
      have hR : (U \ S).Nonempty := sdiff_nonempty.mpr hsU.2
      have hsub : U \ S ⊂ U := sdiff_ssubset hsU.1 hS
      obtain ⟨b,c,hb,hc,hbc⟩ := split_value a
      obtain ⟨f,he,hf'⟩ := ih S hsU hS b (fun _ => hb)
      obtain ⟨g,hg,hg'⟩ := ih _ hsub hR c (fun _ => hc)
      let d (v : V) := if v ∈ S then f v else g v
      have hleft (A : Finset V) (hA : A ⊆ S) : ∑ v ∈ A, d v = ∑ v ∈ A, f v :=
        sum_congr rfl fun _ h => if_pos (hA h)
      have hright (A : Finset V) (hA : A ⊆ U \ S) : ∑ v ∈ A, d v = ∑ v ∈ A, g v :=
        sum_congr rfl fun _ h => if_neg (mem_sdiff.mp (hA h)).2
      have hd : ∑ v ∈ U, d v = a := by
        rw [← sum_sdiff hsU.1,hleft S Subset.rfl,hright _ Subset.rfl,he,hg,add_comm,hbc]
      refine ⟨d,hd,fun A hA hU => ?_⟩
      by_cases h : A = U
      · subst A
        rw [hd]
        exact ha hA
      have hP : A ∈ P := mem_filter.mpr ⟨hA,Finset.ssubset_iff_subset_ne.mpr ⟨hU,h⟩⟩
      have hdich : A ⊆ S ∨ A ⊆ U \ S := by
        rcases hl A hA S hsF with h'|h'|h'
        · exact Or.inl h'
        · exact Or.inl (le_of_eq (eq_of_subset_of_card_le h' (hmax A hP)).symm)
        · exact Or.inr (fun v hv => mem_sdiff.mpr ⟨hU hv,disjoint_left.mp h' hv⟩)
      rcases hdich with h'|h'
      · rw [hleft A h']
        exact hf' A hA h'
      rw [hright A h']
      exact hg' A hA h'
    obtain ⟨v,hv⟩ := hu
    let d (i : V) := if v = i then a else 0
    have he : ∑ i ∈ U, d i = a := by simp [d,hv]
    refine ⟨d,he,fun A hA hU => ?_⟩
    have hu' : A = U := by
      by_contra hh
      exact hp ⟨A,mem_filter.mpr ⟨hA,Finset.ssubset_iff_subset_ne.mpr ⟨hU,hh⟩⟩⟩
    subst A
    rw [he]
    exact ha hA

#print axioms laminar_labels

end
end RailBridge.Transport
