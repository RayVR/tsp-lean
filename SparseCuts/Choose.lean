import SparseCuts.Keep
import SparseCuts.Selection

/-!
# A set of connectors with a strong core

All edges that some subset of D can block lie near the same partition.
The partition depends on D alone. This uniformity permits the choice
of a set that connects the first factor.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired CycleMidpoint StableTrees FactorBridges
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r k t : ℕ} {e f : E} {A S P D X : Finset E} {U W J : Finset V}

variable [Fintype V] {C K Z : Finset V}

theorem free (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 6) (hw : Width g 4 10) (hr : 2 ≤ t)
    (hp : D.biUnion (near g) ⊆ X)
    (hj : (g e).1 ∈ J) (hJ : SmallSide g t (D.biUnion (near g)) J) (hb : border g J ⊆ X)
    (h : Disjoint (ball g (t+1) e) X) : ¬ Blocks (Safe g) D e := by
  have hel : Disjoint (ball g (t+1) e) (D.biUnion (near g)) := h.mono_right hp
  have hd : Disjoint (ball g (t+1) e) D :=
    disjoint_left.mpr fun _ ha => (away_from hl (disjoint_left.mp hel ha)).1
  rintro (he|⟨F,hf,hs,hn⟩)
  · exact disjoint_left.mp hd (center hl _ _) he
  apply hn
  intro S hS
  by_cases he : e ∈ S
  · have hh : S.erase e ⊆ F := by
      intro a ha
      exact (mem_insert.mp (hS (mem_of_mem_erase ha))).resolve_left (ne_of_mem_erase ha)
    have hs' := hs _ hh
    have hv : vertices g S = vertices g (S.erase e) ∪ zone g 0 e := by
      rw [zone,ball,← vertices_union]
      congr 1
      ext a
      by_cases hh : a = e <;> simp [hh,he]
    have hsub := hh.trans hf
    refine ⟨by rw [← insert_erase he]; exact new_apart hl hs'.1 (hd.mono (nested hl (by omega)) hsub),?_⟩
    rw [hv,show ∀ U Z : Finset V, (U ∪ Z)ᶜ = Uᶜ \ Z by intros; ext; simp]
    have hm : (vertices g D)ᶜ ⊆ (vertices g (S.erase e))ᶜ :=
      fun _ h => mem_compl.mpr fun h' => mem_compl.mp h (vertices_mono hsub h')
    exact keep hg hl ht hw hs'.2 ((inside_core hl hel).trans hm)
      (within hl hj (h.mono (nested hl (by omega)) hb))
      (fun a ha => by
        obtain ⟨hx,hy⟩ := mem_inside.mp (away_from hl ha).2
        exact mem_inside.mpr ⟨hm hx,hm hy⟩) hJ
  exact hs S (fun a ha => (mem_insert.mp (hS ha)).resolve_left (fun h => he (h ▸ ha)))

def cost (t : ℕ) := 64 * 8^(t+1)

theorem size (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 6) (hw : Width g 4 10) (hr : 2 ≤ t) (hw' : Width g t 16)
    (T D : Finset E) (hb : ∀ a ∈ T, Blocks (Safe g) D a) : T.card ≤ cost t * D.card := by
  obtain ⟨X,hp,hc,hh⟩ := regions hg hl (by omega) hw' (D.biUnion (near g))
  have hs : T ⊆ X.biUnion (ball g (t+1)) := by
    intro a ha
    obtain ⟨J,hj,hJ,hx⟩ := hh (g a).1
    by_contra hn
    apply free hg hl ht hw hr hp hj hJ hx _ (hb a ha)
    exact disjoint_left.mpr fun b hb' hx' =>
      hn (mem_biUnion.mpr ⟨b,hx',StableTrees.reverse hl hb'⟩)
  have hn : (D.biUnion (near g)).card ≤ D.card * 8 := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := D) (f := fun e => (near g e).card)
      (g := fun _ => 8) (fun e _ => (card_union_le _ _).trans (by rw [hg.degree,hg.degree]))
  have hh' : (X.biUnion (ball g (t+1))).card ≤ X.card * 8^(t+1) := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := X) (f := fun e => (ball g (t+1) e).card)
      (g := fun _ => 8^(t+1)) (fun e _ => volume hg e (t+1))
  refine (card_le_card hs).trans (hh'.trans ?_)
  rw [cost,mul_right_comm 64]
  exact Nat.mul_le_mul_right _ (by omega)

theorem choose [Nonempty V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : FactorSwap.Girth g 6) (hw : Width g 4 10) (hr : 2 ≤ t) (hw' : Width g t 16)
    (ha : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, (g e).1 ∈ U ↔ (g e).2 ∈ U) → 4 * cost t ≤ (border g U).card) :
    ∃ S ⊆ Aᶜ, Good g S ∧ Connected g (A ∪ S) := by
  have hd : ClosedDown (Safe g) := fun _ _ h hs _ h' => hs _ (h'.trans h)
  obtain ⟨S,hs,hS,hc⟩ := select (connected_of_four_cuts hg.cuts) hd (start hg hl ht hw)
    (by unfold cost; positivity) (size hg hl ht hw hr hw') ha
  exact ⟨S,hs,hS _ Subset.rfl,hc⟩

#print axioms choose

end
end RailBridge.SparseCuts
