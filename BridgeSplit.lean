import BridgeFill

/-!
# A split cover with doubled bridges

The two cap directions have the same single edges, bridges and port
parities. Reverse the index of each cap edge. The available exchange counts
then add to twice the surplus.
-/

namespace RailBridge.Subdivision.Triangles

open Finset CapRow

variable {I J : Type} [DecidableEq I] [Fintype J]

/-- A finite law for the average of opposite projections. The surplus at
a label controls the difference of the bridge counts at each port. On an
unsaturated edge the head must have room for dummy pairs. -/
structure BridgeSplit (R : Equiv.Perm (I × Bool)) (k : ℕ)
    (S T : J → Finset (I × Bool)) (u : J → I → ℕ) (t : I → ℕ) : Prop where
  size : Fintype.card J = 3*k
  join : ∀ j, Minimal (fun U => Connected (fun p => (p.1,(R p).1)) (S j ∪ U)) (T j)
  apart : ∀ j, ∀ p ∈ T j, R p ∉ T j
  parity : ∀ j p, u j p.1 =
    ((if p ∈ S j then 1 else 0) + if R.symm p ∈ S j then 1 else 0) % 2
  quota : ∀ i, ∑ j, u j i = 2*k + t i
  edges : ∀ p, copies S p + 2 * copies T p ≤ 2*k
  balance : ∀ p, 2 * copies T p ≤ t p.1 + 2 * copies T (R.symm p) ∧
    2 * copies T (R.symm p) ≤ t p.1 + 2 * copies T p
  room : ∀ p, 2*k ≤ copies S p + 2 * copies T p +
    2 * spaces S T (fun j => u j (R p).1) p (R.symm p) ∧
    2*k ≤ copies S p + 2 * copies T p + 2 * spaces S T (fun j => u j p.1) p (R p)

namespace BridgeSplit

variable {R : Equiv.Perm (I × Bool)} {k : ℕ} {S T : J → Finset (I × Bool)}
    {u : J → I → ℕ} {t : I → ℕ}

omit [Fintype J] in
private theorem reverse_minimal {A B : Finset (I × Bool)}
    (h : Minimal (fun U => Connected (fun p => (p.1,(R p).1)) (A ∪ U)) B) :
    Minimal (fun U => Connected (fun p => (p.1,(R.symm p).1)) (A.image R ∪ U)) (B.image R) := by
  refine ⟨?_,?_⟩
  · intro f hf
    apply h.1 f
    intro p hp
    have hx := hf (R p) (by rw [← image_union]; exact mem_image_of_mem _ hp)
    simpa using hx.symm
  intro U hu hsub
  have he : Connected (fun p => (p.1,(R p).1)) (A ∪ U.image R.symm) := by
    intro f hf
    apply hu f
    intro p hp
    have hx := hf (R.symm p) (by
      rcases mem_union.mp hp with hp | hp
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
        exact mem_union_left _ (by simpa using ha)
      exact mem_union_right _ (mem_image_of_mem _ hp))
    simpa using hx.symm
  have hle : U.image R.symm ⊆ B := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (hsub ha)
    simpa using hb
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,hba⟩ := mem_image.mp (h.2 he hle ha)
  rw [← hba,Equiv.apply_symm_apply]
  exact hb

theorem reverse_copies (R : Equiv.Perm (I × Bool)) (S : J → Finset (I × Bool)) (p) :
    copies (fun j => (S j).image R) p = copies S (R.symm p) := by
  simp [copies,Equiv.apply_eq_iff_eq_symm_apply]

theorem reverse (h : BridgeSplit R k S T u t) :
    BridgeSplit R.symm k (fun j => (S j).image R) (fun j => (T j).image R) u t := by
  refine ⟨h.size,fun j => reverse_minimal (h.join j),?_,?_,h.quota,?_,?_,?_⟩
  · intro j p hp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    rw [Equiv.symm_apply_apply] at hq
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    exact h.apart j b hb ha
  · intro j p
    simp only [mem_image,Equiv.apply_eq_iff_eq_symm_apply,Equiv.symm_symm,
      Equiv.symm_apply_apply,exists_eq_right]
    rw [h.parity j p,add_comm]
  · intro p
    simpa only [reverse_copies] using h.edges (R.symm p)
  · intro p
    simp only [reverse_copies,Equiv.symm_symm,Equiv.symm_apply_apply]
    exact (h.balance p).symm
  intro p
  have hr := h.room (R.symm p)
  simp only [reverse_copies,Equiv.symm_symm,spaces,mem_image,Equiv.apply_eq_iff_eq_symm_apply,
    exists_eq_right,Equiv.apply_symm_apply,Equiv.symm_apply_apply] at hr ⊢
  exact hr.symm

#print axioms reverse

end BridgeSplit

end RailBridge.Subdivision.Triangles
