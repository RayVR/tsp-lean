import ShoreChoice
import ShoreParity

/-!
# The two labels on a tight shore

A cell is the set of vertices with a given tuple of labels.
An atom is a set of vertices that have the same membership in all tight shores.
Select the pairs on representatives of the atoms.
Use the same order for the initial endpoints.
-/

namespace RailBridge.Uniform.FourPorts

open Finset

variable {V I : Type}
variable [DecidableEq V]

omit [DecidableEq V] in
/-- Select one representative for each membership pattern. -/
private theorem representatives [Nonempty V] (A : Finset (Finset V)) :
    ∃ a : V → V, (∀ v, ∀ S ∈ A, (a v ∈ S ↔ v ∈ S)) ∧
      ∀ x y, (∀ S ∈ A, (x ∈ S ↔ y ∈ S)) → a x = a y := by
  let m (x : V) : ↥A → Prop := fun S => x ∈ S.val
  refine ⟨fun x => Function.invFun m (m x), ?_, ?_⟩
  · intro v S hS
    have heq : m (Function.invFun m (m v)) = m v := Function.invFun_eq ⟨v, rfl⟩
    exact Iff.of_eq (congrFun heq ⟨S, hS⟩)
  · intro x y h
    have hxy : m x = m y := funext fun S => propext (h S.val S.prop)
    exact congrArg (Function.invFun m) hxy

variable [Fintype V] [Fintype I] [DecidableEq I]

/-- If all integer functions on a closed set of label tuples are sums of color functions,
one cell is not a tight shore. -/
theorem shore_classes (K : Finset V) (hne : K.Nonempty)
    (p : I → Fin 4 → V) (hp : ∀ i j, p i j ∈ K)
    (A : Finset (Finset V))
    (hcell : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty → S ∪ T ∈ A ∧ S ∩ T ∈ A)
    (he : ∀ S ∈ A, (∑ i, ∑ j, if p i j ∈ S then (1 : ZMod 2) else 0) = 0)
    (hx : ∀ S ∈ A, Splits p S) :
    ∃ q, Reorders p q ∧
      ∀ f : Fin 3 → V → V, Follows q (f 0) (f 1) →
    let t := fun v (i : Fin 3) => f i v
    let cell := fun z => K.filter fun v => t v = z
    ∀ W : Finset (Fin 3 → V), W.Nonempty → W ⊆ K.image t →
      (∀ x ∈ W, ∀ y ∈ K.image t, x 0 = y 0 ∨ x 1 = y 1 → y ∈ W) →
      (∀ p : (Fin 3 → V) → ℤ, ∃ u v : V → ℤ, ∀ z ∈ W, p z = u (z 0) + v (z 1)) →
      ∃ z ∈ W, cell z ∉ A := by
  haveI : Nonempty V := ⟨hne.choose⟩
  obtain ⟨a, ha, hsame⟩ := representatives A
  let r := fun i j => a (p i j)
  have hr : EvenTips r := by
    intro g
    exact shore_parity A p (fun S hS T hT h => (hcell S hS T hT h).2) he
      (fun v => g (a v)) (fun x y h => congrArg g (hsame x y h))
  have hsplit (S) (hS : S ∈ A) : Splits r S := by
    obtain ⟨i, j, k, hj, hk⟩ := hx S hS
    exact ⟨i, j, k, (ha _ S hS).mpr hj, mt (ha _ S hS).mp hk⟩
  obtain ⟨b, hb, hkeep, htest⟩ := shore_choice r hr A
    (fun S hS T hT h => (hcell S hS T hT h).1) hsplit
  have hbr := hb.symm
  choose σ hσ using hb
  let q := fun i j => p i (σ i j)
  have hbq (i j) : b i j = a (q i j) := hσ i j
  have hq (i j) : q i j ∈ K := hp i _
  refine ⟨q, fun i => ⟨σ i, fun _ => rfl⟩, ?_⟩
  intro f hf t cell W hneW hW hclose hrep
  by_contra! hbad
  let U := K.filter fun x => t x ∈ W
  have hcc {z} (hz : z ∈ W) : cell z ⊆ U := by
    intro x hx
    obtain ⟨hxK, hxz⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxK, hxz.symm ▸ hz⟩
  have hau (x : V) : a x ∈ U ↔ x ∈ U := by
    constructor
    · intro h
      have hw := (mem_filter.mp h).2
      exact hcc hw ((ha x _ (hbad _ hw)).mp (mem_filter.mpr ⟨(mem_filter.mp h).1, rfl⟩))
    · intro h
      have hw := (mem_filter.mp h).2
      exact hcc hw ((ha x _ (hbad _ hw)).mpr (mem_filter.mpr ⟨(mem_filter.mp h).1, rfl⟩))
  have hat (x : V) (hx : x ∈ U) : t (a x) = t x := by
    have hw := (mem_filter.mp hx).2
    exact (mem_filter.mp ((ha x _ (hbad _ hw)).mpr (mem_filter.mpr ⟨(mem_filter.mp hx).1, rfl⟩))).2
  have hac (x y : V) (hx : x ∈ K) (hy : y ∈ K)
      (h : f 0 x = f 0 y ∨ f 1 x = f 1 y) : x ∈ U ↔ y ∈ U := by
    simp only [U, mem_filter, hx, hy, true_and]
    exact ⟨fun h' => hclose _ h' _ (mem_image_of_mem t hy) h,
      fun h' => hclose _ h' _ (mem_image_of_mem t hx) (h.imp Eq.symm Eq.symm)⟩
  have hu : Closed r U := by
    apply hbr.closed
    apply hkeep.closed
    intro i
    simp only [hbq, hau]
    exact ⟨hac _ _ (hq i 0) (hq i 1) (Or.inl (hf i).1),
      hac _ _ (hq i 2) (hq i 3) (Or.inr (hf i).2)⟩
  obtain ⟨z, hz⟩ := hneW
  obtain ⟨S, -, hside, hno⟩ := htest _ hu ⟨_, hbad z hz, hcc hz⟩
  let value := fun z => if cell z ⊆ S then (1 : ℤ) else 0
  obtain ⟨u, v, huv⟩ := hrep value
  let g := fun (l : Fin 3) (w : V → ℤ) x => if x ∈ U then w (f l x) else 0
  have heq (l : Fin 3) (w : V → ℤ) (x : V) : g l w (a x) = g l w x := by
    by_cases h : x ∈ U
    · have hh : f l (a x) = f l x := congrFun (hat x h) l
      simp [g, hau, h, hh]
    · simp [g, hau, h]
  apply hno
  refine ⟨g 0 u, g 1 v, ?_, ?_⟩
  · intro i
    have hred := hac _ _ (hq i 0) (hq i 1) (Or.inl (hf i).1)
    have hblue := hac _ _ (hq i 2) (hq i 3) (Or.inr (hf i).2)
    simp only [hbq, heq]
    simp [g, hred, hblue, (hf i).1, (hf i).2]
  · intro x hx
    have hw := (mem_filter.mp hx).2
    have hmem : x ∈ cell (t x) := mem_filter.mpr ⟨(mem_filter.mp hx).1, rfl⟩
    have hiff : cell (t x) ⊆ S ↔ x ∈ S := by
      refine ⟨fun h => h hmem, fun h => ?_⟩
      exact (hside _ (hbad _ hw) (hcc hw)).resolve_right fun hd => disjoint_left.mp hd hmem h
    simpa only [value, g, if_pos hx, hiff, t] using (huv _ hw).symm

#print axioms shore_classes

end RailBridge.Uniform.FourPorts
