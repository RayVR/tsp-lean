import TurnJoins.Reserve
import InteriorEdgeRank

/-!
# The effect of root deletion on two complementary colors

Every class of interior labels that touches the root has two or
more edges to it. The four root edges pay for the two colors together.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {X Y P : Finset E} {r : V}

open scoped Classical

private theorem erase_contacts (hX : EvenState g X) (f : V → V)
    (hf : ∀ e ∈ X, f (interior g r e).1 = f (interior g r e).2) :
    let T := X ∩ star g none
    let l (e) := f ((tip g none e).getD r)
    2 * (T.image l).card ≤ T.card := by
  intro T l
  have h (v : V) (hv : v ∈ T.image l) : 2 ≤ (T.filter fun e => l e = v).card := by
    let A := univ.filter fun u => f u = v
    have he : (T.filter fun e => l e = v) = X ∩ border g (A.image some) := by
      ext e
      by_cases ht : e ∈ X
      · have hu := hf e ht
        rcases h : g e with ⟨_|a,_|b⟩ <;>
          simp [h,T,Paired.star,l,tip,A,ht,mem_border,Paired.interior] at hu ⊢
        simp [hu]
      simp [T,ht]
    have ho : Even (T.filter fun e => l e = v).card := by
      rw [he]
      exact even_inter_border hX _
    obtain ⟨e,he',h₀⟩ := mem_image.mp hv
    have hp : 0 < (T.filter fun e => l e = v).card := card_pos.mpr ⟨e,mem_filter.mpr ⟨he',h₀⟩⟩
    rw [Nat.even_iff] at ho
    omega
  have hh := sum_le_sum h
  rw [sum_const,smul_eq_mul,mul_comm] at hh
  exact hh.trans_eq (card_eq_sum_card_fiberwise fun e he => mem_image_of_mem l he).symm

theorem erase_rank [Nonempty V] (hg : Quartic g) (hX : EvenState g X)
    (r : V) (P : Finset E) :
    2 * repairRank (interior g r) X P + 2 ≤
      2 * repairRank g X (P ∪ star g none) + (X ∩ star g none).card := by
  obtain ⟨f,hf,hcount⟩ := repair_rank_labels (interior_connected hg r) X P
  let T := X ∩ star g none
  let L := T.image fun e => f ((tip g none e).getD r)
  have hu : 2 * L.card ≤ T.card := erase_contacts hX f (fun e he => hf e (.inl he))
  let φ (a : V) : Option V := if a ∈ L then none else some a
  let F := Option.elim' none (φ ∘ f)
  have hh (e) (he : e ∈ X ∨ e ∉ P ∪ star g none) : F (g e).1 = F (g e).2 := by
    have hc : f (interior g r e).1 = f (interior g r e).2 :=
      hf e (he.imp_right fun h h' => h (mem_union_left _ h'))
    have h₀ (h : e ∈ star g none) : f ((tip g none e).getD r) ∈ L :=
      mem_image_of_mem _ (mem_inter.mpr ⟨he.resolve_right fun hn => hn (mem_union_right _ h),h⟩)
    rcases h : g e with ⟨_|a,_|b⟩ <;>
      simp [h,Paired.star,tip,Paired.interior,F,φ] at h₀ hc ⊢
    · simp [h₀]
    · simp [h₀]
    simp [hc]
  have hbound := labels_le_repair_rank (connected_of_four_cuts hg.cuts) F hh
  have he : univ.image F = insert none (((univ.image f) \ L).image some) := by
    ext a
    cases a with
    | none => exact iff_of_true (mem_image.mpr ⟨none,mem_univ _,rfl⟩) (mem_insert_self _ _)
    | some v =>
      constructor
      · rintro h
        obtain ⟨_|w,_,h⟩ := mem_image.mp h
        · contradiction
        change φ (f w) = some v at h
        simp only [φ] at h
        split at h
        · contradiction
        rename_i hw
        obtain rfl := Option.some.inj h
        exact mem_insert_of_mem (mem_image_of_mem some
          (mem_sdiff.mpr ⟨mem_image_of_mem f (mem_univ w),hw⟩))
      intro h
      obtain ⟨v',hv',he⟩ := mem_image.mp (mem_of_mem_insert_of_ne h (by simp))
      obtain rfl := Option.some.inj he
      obtain ⟨hw,hne⟩ := mem_sdiff.mp hv'
      obtain ⟨w,_,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨some w,mem_univ _,by simp [F,φ,hne]⟩
  rw [he,card_insert_of_not_mem (by simp),card_image_of_injective _ (Option.some_injective V)] at hbound
  have hs := card_sdiff_add_card_inter (univ.image f) L
  have ht := card_le_card (show (univ.image f) ∩ L ⊆ L from inter_subset_right)
  have hp : 0 < (univ.image f).card := card_pos.mpr ⟨_,mem_image_of_mem f (mem_univ r)⟩
  change _ ≤ _ + T.card
  omega

#print axioms erase_rank

end
end RailBridge.FactorSwap
