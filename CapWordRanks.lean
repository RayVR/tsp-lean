import BinaryAvoidance

/-!
# Component counts for two complementary choices

Work over the binary field. The labels that are constant on selected sides
form a subspace. A change at a unique visit gives one equation on the sum
of the two subspaces.
-/

namespace RailBridge.CapWord

open Finset Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {V I : Type}

/-- A cyclic list of labels. Positions can have equal labels. -/
structure Word (I V : Type) where
  pos : I → V
  next : Equiv.Perm I
  cyclic : ∀ f : I → 𝔽, (∀ i, f i = f (next i)) → ∀ i j, f i = f j

variable (U : Word I V) (x : I → Bool)

/-- The bit changes at position i. The edge with index i leaves this position. -/
def Change (i : I) : Prop := x (U.next.symm i) ≠ x i

instance (i : I) : Decidable (Change U x i) := by unfold Change; infer_instance

/-- Labels constant on each side of color b. -/
def space (b : Bool) : Submodule 𝔽 (V → 𝔽) where
  carrier := {p | ∀ i, x i = b → p (U.pos i) = p (U.pos (U.next i))}
  add_mem' := by
    intro p q hp hq i h
    simp only [Pi.add_apply, hp i h, hq i h]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro a p hp i h
    simp only [Pi.smul_apply, hp i h]

theorem agree (p : V → 𝔽) (hp : p ∈ space U x false ⊓ space U x true) (i j : I) :
    p (U.pos i) = p (U.pos j) := by
  refine U.cyclic (fun k => p (U.pos k)) (fun k => ?_) i j
  cases h : x k
  · exact hp.1 k h
  · exact hp.2 k h

variable [Fintype I]

/-- The binary boundary of one color, evaluated on vertex labels. -/
def boundary (p : V → 𝔽) : 𝔽 :=
  ∑ i, if x i then p (U.pos i) - p (U.pos (U.next i)) else 0

theorem boundary_add (p q : V → 𝔽) :
    boundary U x (p + q) = boundary U x p + boundary U x q := by
  unfold boundary
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases x i <;> simp [add_sub_add_comm]

theorem boundary_eq_zero {b : Bool} {p : V → 𝔽} (hp : p ∈ space U x b) :
    boundary U x p = 0 := by
  cases b
  · have he (i : I) :
        (if x i then p (U.pos i) - p (U.pos (U.next i)) else 0) =
          p (U.pos i) - p (U.pos (U.next i)) := by
      cases h : x i
      · simp [hp i h]
      · rfl
    unfold boundary
    simp_rw [he]
    rw [sum_sub_distrib, Equiv.sum_comp U.next (fun i => p (U.pos i)), sub_self]
  unfold boundary
  refine sum_eq_zero (fun i _ => ?_)
  split
  · exact sub_eq_zero.mpr (hp i ‹_›)
  · rfl

variable [DecidableEq V]

/-- The value at a single label records the parity of changes there. -/
theorem boundary_at (v : V) :
    boundary U x (fun w => if w = v then 1 else 0) =
      ∑ i, if U.pos i = v ∧ Change U x i then (1 : 𝔽) else 0 := by
  let p : V → 𝔽 := fun w => if w = v then 1 else 0
  have he := Equiv.sum_comp U.next.symm
    (fun i => if x i then p (U.pos (U.next i)) else 0)
  simp only [Equiv.apply_symm_apply] at he
  change boundary U x p = _
  unfold boundary
  have hs (i : I) :
      (if x i then p (U.pos i) - p (U.pos (U.next i)) else 0) =
      (if x i then p (U.pos i) else 0) -
        (if x i then p (U.pos (U.next i)) else 0) := by
    split <;> simp
  simp_rw [hs]
  rw [sum_sub_distrib, ← he, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : U.pos i = v
  · cases h₁ : x (U.next.symm i) <;> cases h₂ : x i <;>
      simp [p, h, Change, h₁, h₂]
  simp [p,h]

theorem boundary_unique {i : I} (hi : ∀ j, U.pos j = U.pos i → j = i) :
    boundary U x (fun w => if w = U.pos i then 1 else 0) =
      if Change U x i then 1 else 0 := by
  rw [boundary_at, sum_eq_single i]
  · simp
  · intro j _ h
    simp [show U.pos j ≠ U.pos i from mt (hi j) h]
  · simp

variable [Fintype V]

/-- The image of a partition has at most as many parts as the dimension
of any subspace that includes all binary labels on its parts. -/
theorem image_le {S : Submodule 𝔽 (V → 𝔽)} (g : V → V)
    (h : ∀ f : V → 𝔽, f ∘ g ∈ S) :
    (univ.image g).card ≤ finrank 𝔽 S := by
  let K := univ.image g
  have hg (v : V) : g v ∈ K := mem_image_of_mem g (mem_univ v)
  let L : (↥K → 𝔽) →ₗ[𝔽] S :=
    { toFun := fun f => ⟨fun v => f ⟨g v,hg v⟩, by
        let p : V → 𝔽 := fun v => if hv : v ∈ K then f ⟨v,hv⟩ else 0
        convert h p using 1
        ext v
        simp [p,hg]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    intro f f' he
    funext w
    rcases w with ⟨w,hw⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact congrFun (congrArg Subtype.val he) v
  simpa only [finrank_pi,Fintype.card_coe,K] using
    (LinearMap.finrank_le_finrank_of_injective hi)

omit [DecidableEq V] in
theorem dimension_le {S : Submodule 𝔽 (V → 𝔽)} {K : Finset V}
    (h : ∀ p ∈ S, (∀ v ∈ K, p v = 0) → p = 0) :
    finrank 𝔽 S ≤ K.card := by
  let L : S →ₗ[𝔽] (↥K → 𝔽) :=
    { toFun := fun p v => p.val v.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    exact Subtype.ext (h _ p.property fun v hv => congrFun hp ⟨v,hv⟩)
  simpa only [finrank_pi,Fintype.card_coe] using
    (LinearMap.finrank_le_finrank_of_injective hi)

end
end RailBridge.CapWord
