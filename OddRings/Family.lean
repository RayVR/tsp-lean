import OddRings.Disjoint
import BipartiteMarks

/-!
# A linear family of failures of the balanced six-cut test

For each integer m of two or more the graph has 72m cities.
It admits a proper four-coloring. Every such coloring fails on m
disjoint cuts. The same graphs have eighteen tours at eleven ninths.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Branch Paired PairRank SixBlock Layers Equiv

/-- A proper coloring exists. The obstruction concerns what it
can do simultaneously on several cuts. -/
theorem exists_proper {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {g : E → V × V} {b : V → Bool}
    (hz : ∀ e, b (g e).1 ≠ b (g e).2)
    (hd : ∀ v, (star g v).card = 4) : ∃ k, Proper g k := by
  choose p hp using side_end hz
  have h (c : Bool) (v : {u // b u = c}) : (univ.filter fun e => p c e = v).card = 4 := by
    rw [← hd v.val]
    congr 1
    ext e
    simp [hp]
  obtain ⟨k,hl,hr⟩ := CutParityLaw.regular_coloring 4 _ _ (h false) (h true)
  have hu (v : V) (j : Fin 4) : ∃! e, e ∈ star g v ∧ k e = j := by
    have hh (c) (v : {u // b u = c}) : ∃! e, p c e = v ∧ k e = j := by
      cases c
      · exact hl _ _
      exact hr _ _
    simpa only [hp] using hh (b v) ⟨v,rfl⟩
  refine ⟨k,fun v => ?_⟩
  choose a ha using fun j => (hu v j).exists
  have hinj : Function.Injective a :=
    fun i j h => (ha i).2.symm.trans ((congrArg k h).trans (ha j).2)
  refine ⟨a,hinj,eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => (ha i).1)) ?_,
    fun i => (ha i).2⟩
  rw [hd,card_image_of_injective _ hinj]
  simp

#print axioms exists_proper

/-- The expansion bound is uniform in m. Each failed test comes from
a separate group of eight blocks. The colors can vary across the groups. -/
theorem family (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (City (Fin m)) = 72*m ∧
    ∃ g : BandEdge (Fin m) → City (Fin m) × City (Fin m),
      Function.Injective (fun e => s((g e).1,(g e).2)) ∧
      (∀ e, bipartition (g e).1 ≠ bipartition (g e).2) ∧
      Quartic g ∧ SixCuts g ∧ Expands g 2334 ∧
      (∃ k, Proper g k) ∧ LinkBound g 9 (11/9) ∧
      ∀ k, Proper g k → ∃ S : Fin m → Finset (City (Fin m)),
        (∀ i j, i ≠ j → Disjoint (S i) (S j) ∧ Disjoint (border g (S i)) (border g (S j))) ∧
        ∀ i, ((S i).filter fun v => bipartition v = false).card =
          ((S i).filter fun v => bipartition v = true).card ∧
          (border g (S i)).card = 6 ∧ (Ten.ports g bipartition (S i) false).card = 3 ∧
          ∃ d, 2 ≤ (edges k d ∩ Ten.ports g bipartition (S i) false).card ∧
            ((univ.filter fun e => k e ≠ d) ∩ border g (S i)).card ≤ 2 := by
  letI : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  obtain ⟨p,hp,he⟩ := orders_exist hm
  have hd := separate hp
  have h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix (wiring p)) f := by
    rw [base_eq]
    exact span_six hp
  have hx : Expands (baseSix (wiring p)) 259 := by
    rw [base_eq]
    exact span_expands he
  have hc := network_cuts h6
  have hb := bands_bipartite p
  have hr (v) : (star (bands p) v).card = 4 := by
    have hl (e) : (bands p e).1 ≠ (bands p e).2 := fun h => hb e (congrArg bipartition h)
    have hh := assembly_regular (wiring p) pole_degree (fun u => if u = v then 1 else 0)
    change ∀ e, (assembly (wiring p) pole port e).1 ≠ (assembly (wiring p) pole port e).2 at hl
    rw [Ten.star_degree hl univ (fun u => if u = v then 1 else 0)] at hh
    simpa [mul_ite] using hh
  refine ⟨by simp [City,Site]; omega,bands p,network_simple hd,hb,⟨hr,hc.1⟩,hc.2,
    network_expansion hx,exists_proper hb hr,eighteen_tours hd h6,fun k hk => ?_⟩
  choose S hS hs using fails_in_each hk
  exact ⟨S,fun i j hij => separate_regions hij (hS i) (hS j),hs⟩

#print axioms family

end
end RailBridge.OddRing
