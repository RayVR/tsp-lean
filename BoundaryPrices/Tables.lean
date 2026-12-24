import BoundaryPrices.Restriction
import BoundaryPrices.Local
import RootedClusters

/-!
# Response tables for a family of shores
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {S : Finset V}
  {w : E → ℝ} {C : V → (E → Bool) → ℝ}
  {F : Finset (Finset V)} {T : Finset V → Row E → Finset (Row E)}

instance : Fintype (Row E) :=
  Fintype.ofEquiv ((E → Bool) × Finset E)
    ⟨fun p => ⟨p.1,p.2⟩,fun r => (r.x,r.H),fun _ => rfl,fun _ => rfl⟩

open scoped Classical

/-- Each shore has a vertex on each side after deletion of the root. -/
def Proper (u : V) (S : Finset V) : Prop :=
  u ∉ S ∧ S.Nonempty ∧ ∃ v, v ∉ S ∧ v ≠ u

/-- The only tests on a local row use its own edges and the tables below it. -/
def candidates (g : E → V × V) (u : V) (F : Finset (Finset V))
    (T : Finset V → Row E → Finset (Row E)) (S : Finset V) (d : Row E) :=
  univ.filter fun r => Local g u S r ∧ Same g S r d ∧
    ∀ U ∈ F, U ⊂ S → Selected g T U r

/-- The table contains only interior edges. Representatives keep the full minimum. -/
def Stores (g : E → V × V) (u : V) (w : E → ℝ) (C : V → (E → Bool) → ℝ)
    (F : Finset (Finset V)) (T : Finset V → Row E → Finset (Row E)) (S : Finset V) : Prop :=
  ∃ k : Row E → Finset (Row E), ∀ d,
    k d ⊆ candidates g u F T S d ∧
    (k d).card ≤ limit g u S d ∧
    T S d = (k d).image (takeEdges (inside g S)) ∧
    Represents g u S d w C (candidates g u F T S d) (fun _ => k d)

theorem Stores.bound (h : Stores g u w C F T S) (d : Row E) :
    (T S d).card ≤ limit g u S d := by
  obtain ⟨k,hk⟩ := h
  rw [(hk d).2.2.1]
  exact card_image_le.trans (hk d).2.1

private theorem candidates_update {A : Finset V} (h : ¬ A ⊂ S)
    (t : Row E → Finset (Row E)) :
    candidates g u F (Function.update T A t) S =
      candidates g u (F.erase A) T S := by
  funext d
  have heq (r : Row E) : (∀ U ∈ F, U ⊂ S → Selected g (Function.update T A t) U r) ↔
      ∀ U ∈ F.erase A, U ⊂ S → Selected g T U r := by
    constructor
    · intro hs U hU hu
      obtain ⟨hn,hm⟩ := mem_erase.mp hU
      simpa only [Selected,Function.update_of_ne hn] using hs U hm hu
    · intro hs U hU hu
      have hn : U ≠ A := by rintro rfl; exact h hu
      simpa only [Selected,Function.update_of_ne hn] using hs U (mem_erase.mpr ⟨hn,hU⟩) hu
  ext r
  simp only [candidates,mem_filter,heq]

/-- Tables can be built in order of increasing shore size. No exterior is fixed. -/
theorem tables_exist (hg : Quartic g) (hc : ∀ v, StarPrice (star g v) (C v))
    (hp : ∀ S ∈ F, Proper u S) (w : E → ℝ) :
    ∃ T, ∀ S ∈ F, Stores g u w C F T S := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with he|hn
    · subst F
      exact ⟨fun _ _ => ∅,by simp⟩
    obtain ⟨S,hS,hmax⟩ := exists_max_image F card hn
    obtain ⟨T,hT⟩ := ih _ (erase_ssubset hS) (fun U hU => hp U (mem_erase.mp hU).2)
    obtain ⟨hu,hpos,hout⟩ := hp S hS
    have hloc (d) (r) (hr : r ∈ candidates g u (F.erase S) T S d) :
        Local g u S r ∧ Same g S r d := by
      obtain ⟨_,hl,hs,_⟩ := mem_filter.mp hr
      exact ⟨hl,hs⟩
    choose k hk hsize hrep using fun d => local_table hg hu hpos hout (hloc d) w C hc
    let t := fun d => (k d).image (takeEdges (inside g S))
    refine ⟨Function.update T S t,?_⟩
    intro U hU
    have hnU : ¬ S ⊂ U := fun h => (not_lt.mpr (hmax U hU)) (card_lt_card h)
    unfold Stores
    rw [candidates_update hnU]
    by_cases he : U = S
    · subst U
      exact ⟨k,fun d => ⟨hk d,hsize d,by rw [Function.update_self],hrep d⟩⟩
    · rw [Function.update_of_ne he]
      exact hT U (mem_erase.mpr ⟨he,hU⟩)

#print axioms tables_exist

end
end RailBridge.ShorePrice
