import IndependentChoice
import Mathlib.Algebra.Field.ZMod

/-!
# Two bits for affine tests

Each test has the same coefficients in the two coordinates.
The two constant terms can differ. A rank condition gives inputs for
which no test returns two zeros.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical

variable {I V : Type} [Fintype I] {K : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

omit [Fintype I] [FiniteDimensional K V] in
theorem prescribe {v : I → V} (h : LinearIndependent K v) (c : I → K) :
    ∃ p : Dual K V, ∀ i, p (v i) = c i := by
  let B := Basis.span h
  obtain ⟨p,hp⟩ := (B.constr K c).exists_extend
  refine ⟨p,fun i => ?_⟩
  have hi := DFunLike.congr_fun hp (B i)
  simpa only [LinearMap.comp_apply,Submodule.subtype_apply,Basis.constr_basis,B,
    Basis.span_apply] using hi

omit [Fintype I] in
private theorem two_slots (f : I → V) (S : Finset I) :
    2 * finrank K (Submodule.span K (f '' (S : Set I))) ≤
      finrank K ↥(S.sup fun i => Submodule.span K ({(f i,0),(0,f i)} : Set (V × V))) := by
  let W := Submodule.span K (f '' (S : Set I))
  let R (i) := Submodule.span K ({(f i,0),(0,f i)} : Set (V × V))
  let U := S.sup R
  have left : W ≤ U.comap (LinearMap.inl K V V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hle : R i ≤ U := Finset.le_sup (f := R) (show i ∈ S from hi)
    exact hle (Submodule.subset_span (show (f i,0) ∈ _ by simp))
  have right : W ≤ U.comap (LinearMap.inr K V V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hle : R i ≤ U := Finset.le_sup (f := R) (show i ∈ S from hi)
    exact hle (Submodule.subset_span (show (0,f i) ∈ _ by simp))
  have hu (x : W × W) : (W.subtype.prodMap W.subtype) x ∈ U := by
    have h₁ : ((x.1 : V),0) ∈ U := left x.1.property
    have h₂ : (0,(x.2 : V)) ∈ U := right x.2.property
    simpa using U.add_mem h₁ h₂
  let L := (W.subtype.prodMap W.subtype).codRestrict U hu
  have hL : Function.Injective L := by
    intro x y hxy
    have he : ((x.1 : V),(x.2 : V)) = ((y.1 : V),(y.2 : V)) := congrArg Subtype.val hxy
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have hh := LinearMap.finrank_le_finrank_of_injective hL
  rw [finrank_prod] at hh
  rw [two_mul]
  exact hh

/-- Select one of the two coordinates at each index. Prescribe the value in that coordinate. -/
theorem two_coordinates (f : I → V)
    (h : ∀ S : Finset I, S.card ≤ 2 * finrank K (Submodule.span K (f '' (S : Set I))))
    (a b : I → K) :
    ∃ p q : Dual K V, ∀ i, p (f i) = a i ∨ q (f i) = b i := by
  let A (i : I) : Set (V × V) := {(f i,0),(0,f i)}
  obtain ⟨g,hg,hi⟩ := independent_choice (K := K) A
    (fun S => (h S).trans (two_slots f S))
  let c (i) := if g i = (f i,0) then a i else b i
  obtain ⟨p,hp⟩ := prescribe hi c
  refine ⟨p.comp (LinearMap.inl K V V),p.comp (LinearMap.inr K V V),fun i => ?_⟩
  change p (f i,0) = a i ∨ p (0,f i) = b i
  have hh := hp i
  unfold c at hh
  split at hh
  · rename_i he
    exact .inl (he ▸ hh)
  rename_i hn
  have he : g i = (0,f i) := (Set.mem_insert_iff.mp (hg i)).resolve_left hn
  exact .inr (he ▸ hh)

/-- Each pair of affine bits has value one in at least one coordinate. -/
theorem two_bits (f : I → V) [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (h : ∀ S : Finset I,
      S.card ≤ 2 * finrank (ZMod 2) (Submodule.span (ZMod 2) (f '' (S : Set I))))
    (a b : I → ZMod 2) :
    ∃ p q : Dual (ZMod 2) V, ∀ i, p (f i) + a i = 1 ∨ q (f i) + b i = 1 := by
  obtain ⟨p,q,hp⟩ := two_coordinates f h (fun i => 1 - a i) (fun i => 1 - b i)
  refine ⟨p,q,fun i => ?_⟩
  rcases hp i with he|he
  · exact .inl (by rw [he,sub_add_cancel])
  exact .inr (by rw [he,sub_add_cancel])

#print axioms prescribe
#print axioms two_coordinates
#print axioms two_bits

end RailBridge.Pairs
