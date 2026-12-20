import EulerColumns
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Vertex weights for the chord equations

The rows and columns use a specified subset of vertices.
-/

namespace RailBridge.Chords
open Finset
variable {V K : Type} [DecidableEq V] [Field K]
    {A : V → V → K} {c : V → K} {S : Finset V}

def row (A : V → V → K) (S : Finset V) (c f : V → K) (v : V) : K :=
  ∑ u ∈ S, A v u * c u * (f u - f v)

def Resolves (A : V → V → K) (S : Finset V) (c : V → K) : Prop :=
  ∀ f, (∀ v ∈ S, row A S c f v = 0) → ∀ u ∈ S, ∀ v ∈ S, f u = f v

noncomputable def neighbors (A : V → V → K) (S : Finset V) (v : V) : Finset V := by
  classical
  exact S.filter fun u => u ≠ v ∧ A u v ≠ 0

/-- Keep the label at the root and the labels off the set. Use the equations elsewhere. -/
def fixedRows (A : V → V → K) (S : Finset V) (c : V → K) (r : V) :
    Module.End K (V → K) where
  toFun f v := if v ∈ S.erase r then row A S c f v else f v
  map_add' f h := by
    funext v
    simp only [Pi.add_apply]
    split
    · simp only [row, Pi.add_apply, add_sub_add_comm, mul_add, sum_add_distrib]
    · rfl
  map_smul' b f := by
    funext v
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split
    · simp only [row, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_left_comm (A _ _ * c _) b, mul_sum]
    · rfl

theorem fixedRows.resolves {r : V} (hr : Function.Injective (fixedRows A S c r)) :
    Resolves A S c := by
  intro f hf u hu v hv
  let F (w : V) := if w ∈ S then f w - f r else 0
  have hz : fixedRows A S c r F = 0 := by
    funext w
    change (if w ∈ S.erase r then row A S c F w else F w) = 0
    split
    next hw =>
      have hm := (mem_erase.mp hw).2
      rw [← hf w hm]
      exact sum_congr rfl fun i hi => by simp [F, hm, hi]
    next hw =>
      by_cases hm : w ∈ S
      · have : w = r := by simpa [hm] using hw
        simp [F, this]
      · simp [F, hm]
  have h0 := hr (hz.trans (map_zero _).symm)
  have he : F u = F v := by rw [h0]; rfl
  simpa [F,hu,hv] using he

def changeAt (A : V → V → K) (S : Finset V) (u r : V) :
    Module.End K (V → K) where
  toFun f v := if v ∈ S.erase r then A v u * (f u - f v) else 0
  map_add' f h := by
    funext v
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' b f := by
    funext v
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split <;> ring

theorem fixedRows_add {u : V} (hu : u ∈ S) (r : V) (b : K) :
    fixedRows A S (Function.update c u (c u + b)) r =
      fixedRows A S c r + b • changeAt A S u r := by
  apply LinearMap.ext
  intro f
  funext v
  simp only [fixedRows, changeAt, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split
  · rw [← sub_eq_iff_eq_add']
    unfold row
    rw [← sum_sub_distrib, sum_eq_single_of_mem u hu]
    · simp only [Function.update_self]
      ring
    · intro w _ hw
      rw [Function.update_of_ne hw, sub_self]
  · ring

omit [DecidableEq V] in
theorem row_balance (ha : ∀ u v, A u v = A v u) (S : Finset V) (c f : V → K) :
    (∑ v ∈ S, c v * row A S c f v) = 0 := by
  have h1 : (∑ v ∈ S, c v * row A S c f v) =
      (∑ v ∈ S, ∑ u ∈ S, c v * A v u * c u * f u) -
      (∑ v ∈ S, ∑ u ∈ S, c v * A v u * c u * f v) := by
    simp only [row, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
    ring
  rw [h1, sub_eq_zero, sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [ha u v]
  ring

theorem Resolves.fixed (hs : Resolves A S c) (ha : ∀ u v, A u v = A v u)
    {r : V} (hr : r ∈ S) (hc : c r ≠ 0) :
    Function.Injective (fixedRows A S c r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hz (v : V) : (if v ∈ S.erase r then row A S c f v else f v) = 0 :=
    congrFun hf v
  have hin (v : V) (hv : v ∈ S) (hne : v ≠ r) : row A S c f v = 0 := by
    simpa only [if_pos (mem_erase.mpr ⟨hne, hv⟩)] using hz v
  have h := row_balance ha S c f
  rw [sum_eq_single_of_mem r hr (fun w hw he => by rw [hin w hw he, mul_zero])] at h
  have hall (v : V) (hv : v ∈ S) : row A S c f v = 0 := by
    by_cases he : v = r
    · subst v
      exact (mul_eq_zero.mp h).resolve_left hc
    exact hin v hv he
  funext v
  change f v = 0
  by_cases hv : v ∈ S
  · rw [hs f hall v hv r hr]
    simpa using hz r
  simpa [hv] using hz v

theorem Resolves.neighbor [Fintype V] [Fintype K] (h : Resolves A S c)
    (ha : ∀ u v, A u v = A v u) {u : V} (hu : u ∈ S)
    (hex : ∃ v ∈ S, v ≠ u ∧ c v ≠ 0) : ∃ v ∈ neighbors A S u, c v ≠ 0 := by
  obtain ⟨v, hv, hvu, hc⟩ := hex
  obtain ⟨f, hf⟩ := Finite.surjective_of_injective (h.fixed ha hv hc) (fun _ => 1)
  have hrow : row A S c f u = 1 := by
    simpa [fixedRows, hu, hvu.symm] using congrFun hf u
  by_contra! hn
  apply one_ne_zero (α := K)
  rw [← hrow]
  apply sum_eq_zero
  intro i hi
  by_cases he : i = u
  · simp [he]
  by_cases hiu : A i u = 0
  · rw [ha u i, hiu, zero_mul, zero_mul]
  rw [hn i (by simp [neighbors, hi, he, hiu]), mul_zero, zero_mul]

end RailBridge.Chords

/-!
# A change in a small set of rows

Each nonzero parameter that gives a kernel vector uses a different eigenspace.
All those eigenvectors have support in the specified rows.
-/

namespace RailBridge.Chords
open Finset

variable {V K : Type} [Field K] [Fintype K] [Fintype V]

theorem few_rows (D B : Module.End K (V → K)) (hd : Function.Injective D)
    (T : Finset V) (hs : ∀ f v, v ∉ T → B f v = 0)
    (hT : T.card + 1 < Fintype.card K) :
    ∃ b : K, b ≠ 0 ∧ Function.Injective ⇑(D + b • B) := by
  classical
  by_contra! h
  let e := LinearEquiv.ofInjectiveEndo D hd
  let L : Module.End K (V → K) := B.comp e.symm.toLinearMap
  have bad (t : Kˣ) : ∃ f, f ≠ 0 ∧ B f = (t : K) • D f := by
    have hbad := h (-((t : K)⁻¹)) (by simp)
    rw [injective_iff_map_eq_zero] at hbad
    push_neg at hbad
    obtain ⟨f, hf, hn⟩ := hbad
    refine ⟨f, hn, ?_⟩
    change D f + (-((t : K)⁻¹)) • B f = 0 at hf
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hf
    rw [hf, smul_smul, mul_inv_cancel₀ t.ne_zero, one_smul]
  choose f hn hf using bad
  have he (t : Kˣ) : L.HasEigenvector (t : K) (D (f t)) := by
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      change B (e.symm (e (f t))) = _
      rw [e.symm_apply_apply, hf]
    · exact fun ht => hn t (hd (ht.trans (map_zero D).symm))
  have hi := L.eigenvectors_linearIndependent' (fun t : Kˣ => (t : K))
    (fun _ _ h => Units.ext h) _ he
  have hproj : LinearIndependent K (fun t : Kˣ => fun v : T => D (f t) v) := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro a ha
    apply hi a
    funext v
    by_cases hv : v ∈ T
    · simpa only [sum_apply, Pi.smul_apply] using congrFun ha ⟨v,hv⟩
    · rw [sum_apply]
      refine sum_eq_zero fun t _ => ?_
      have h1 := congrFun (hf t) v
      simp only [hs _ _ hv, Pi.smul_apply, smul_eq_mul] at h1
      have hz := (mul_eq_zero.mp h1.symm).resolve_left t.ne_zero
      simp [hz]
  have hc := hproj.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_units] at hc
  omega

end RailBridge.Chords
