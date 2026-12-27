import LinkPaths.Double
import Mathlib.Data.Finset.Sum

/-!
# Local constraints on groups of edges

One family consists of disjoint sets of real and auxiliary edges.
The other family consists of the external groups on the real edges
and one full group at each auxiliary vertex.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {E K : Type} {k : ℕ}

/-- A sufficient condition for a label test. The auxiliary edges at
each auxiliary vertex have all k labels. Each local set has distinct
labels. The test depends only on the labels of the real edges. -/
def SlotRule (R : (E → Fin k) → Prop) : Prop :=
  ∃ (I J : Type) (_ : Fintype J) (A : I → Finset (E ⊕ J × Fin k)),
    (∀ i, (A i).card ≤ k) ∧ (∀ i j, ∀ e ∈ A i, e ∈ A j → i = j) ∧
    ∀ c : E ⊕ J × Fin k → Fin k, (∀ i, Set.InjOn c (A i)) →
      (∀ j, Function.Injective (fun a => c (.inr (j,a)))) → R (c ∘ Sum.inl)

variable {R T : (E → Fin k) → Prop} {Z : K → Finset E} {M : Finset E}

theorem SlotRule.one (hm : M.card ≤ k)
    (h : ∀ z : E → Fin k, Set.InjOn z M → R z) : SlotRule R := by
  let A (_ : Unit) : Finset (E ⊕ Empty × Fin k) := M.disjSum ∅
  refine ⟨Unit,Empty,inferInstance,A,by simp [A,hm],by simp,fun c hc _ => h _ ?_⟩
  exact fun _ hu _ hv he => Sum.inl.inj
    (hc () (inl_mem_disjSum.mpr hu) (inl_mem_disjSum.mpr hv) he)

theorem SlotRule.mono (H : SlotRule R) (h : ∀ z, R z → T z) : SlotRule T := by
  obtain ⟨I,J,hJ,A,ha,hd,hc⟩ := H
  exact ⟨I,J,hJ,A,ha,hd,fun c hu hv => h _ (hc c hu hv)⟩

theorem SlotRule.simultaneous [Fintype E] [DecidableEq E] (H : SlotRule R) (hk : 0 < k)
    (hz : ∀ j, (Z j).card ≤ k) (he : ∀ i j, ∀ e ∈ Z i, e ∈ Z j → i = j) :
    ∃ c, R c ∧ ∀ j, Set.InjOn c (Z j) := by
  classical
  obtain ⟨I,J,hJ,A,ha,hd,hc⟩ := H
  let L : K ⊕ J → Finset (E ⊕ J × Fin k) := Sum.elim
    (fun i => (Z i).disjSum ∅) (fun j => univ.image fun a => .inr (j,a))
  have hl : ∀ i, (L i).card ≤ k := by
    rintro (i|j)
    · simpa [L] using hz i
    exact card_image_le.trans (by simp)
  have hu : ∀ i j, ∀ e ∈ L i, e ∈ L j → i = j := by
    rintro (i|i) (j|j) (e|⟨j',a⟩) hi hj <;> simp [L] at hi hj
    · exact congrArg Sum.inl (he _ _ _ hi hj)
    simp_all
  obtain ⟨c,hA,hL⟩ := two_families hk ha hl hd hu
  refine ⟨c ∘ Sum.inl,hc c hA ?_,?_⟩
  · intro j a b h
    have h' := hL (.inr j) (mem_image_of_mem _ (mem_univ a))
      (mem_image_of_mem _ (mem_univ b)) h
    simpa using h'
  exact fun j _ ha _ hb hh => Sum.inl.inj
    (hL (.inl j) (inl_mem_disjSum.mpr ha) (inl_mem_disjSum.mpr hb) hh)

#print axioms SlotRule.simultaneous

/-- Assign one auxiliary vertex to each local set. The set avoids
the specified auxiliary labels at this vertex. -/
theorem SlotRule.parts {I J : Type} [Fintype J] (v : I → J)
    (A : I → Finset E) (D : I → Finset (Fin k))
    (hs : ∀ i, (A i).card + (D i).card ≤ k)
    (ha : ∀ i j, ∀ e ∈ A i, e ∈ A j → i = j)
    (hd : ∀ i j, v i = v j → ∀ e ∈ D i, e ∈ D j → i = j)
    (h : ∀ (c : E → Fin k) (u : J → Fin k → Fin k), (∀ j, Function.Injective (u j)) →
      (∀ i, Set.InjOn c (A i)) →
      (∀ i, ∀ e ∈ A i, ∀ a ∈ D i, c e ≠ u (v i) a) → R c) : SlotRule R := by
  classical
  let L i : Finset (E ⊕ J × Fin k) := (A i).disjSum ((D i).image (Prod.mk (v i)))
  refine ⟨I,J,inferInstance,L,?_,?_,?_⟩
  · intro i
    unfold L
    rw [card_disjSum]
    exact (Nat.add_le_add_left card_image_le _).trans (hs i)
  · rintro i j (e|⟨w,a⟩) hi hj
    · exact ha _ _ _ (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj)
    obtain ⟨b,hb,he⟩ := mem_image.mp (inr_mem_disjSum.mp hi)
    obtain ⟨d,hf,he'⟩ := mem_image.mp (inr_mem_disjSum.mp hj)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he.trans he'.symm)
    exact hd i j h₁ b hb (h₂.symm ▸ hf)
  intro c hc hu
  apply h _ _ hu
  · exact fun i _ he _ hf hh => Sum.inl.inj
      (hc i (inl_mem_disjSum.mpr he) (inl_mem_disjSum.mpr hf) hh)
  intro i e he a ha ht
  have hx := hc i (inl_mem_disjSum.mpr he) (inr_mem_disjSum.mpr (mem_image_of_mem _ ha)) ht
  contradiction

end
end RailBridge.Precolor
