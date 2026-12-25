import TwoCoordinates

/-!
# Binary tests in overlapping groups

Each group permits independent local prescriptions. A family of changes
that affect at most two groups spans the input space.
Two binary assignments can then avoid one forbidden pair at each test.
-/

namespace RailBridge.Pairs

open Module Finset
open scoped Classical

variable {I B V : Type} [Fintype I] [Fintype B] {K : Type} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Fintype B] in
private theorem one_loss (W : Submodule K V) (f : Dual K V) :
    finrank K W ≤ finrank K ↥(W ⊓ LinearMap.ker f) + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker f)
  have h' := Submodule.finrank_le (W ⊔ LinearMap.ker f : Submodule K V)
  have h'' := (LinearMap.range f).finrank_le
  rw [finrank_self] at h''
  have he := f.finrank_range_add_finrank_ker
  omega

/-- At each decrease of the ambient dimension, at most two groups lose a dimension. -/
theorem block_bound (W : Submodule K V) (A : B → Submodule K V)
    (hw : ∀ b, A b ≤ W)
    (hs : ∀ v ∈ W, v ≠ 0 → ∃ f : Dual K V, f v ≠ 0 ∧
      (univ.filter fun b => ¬ A b ≤ LinearMap.ker f).card ≤ 2) :
    (∑ b, finrank K (A b)) ≤ 2 * finrank K W := by
  generalize hn : finrank K W = n
  induction n using Nat.strong_induction_on generalizing W A with
  | h n ih =>
    by_cases he : W = ⊥
    · have ha (b) : A b = ⊥ := le_bot_iff.mp (he ▸ hw b)
      have hz (b) : finrank K (A b) = 0 := by rw [ha]; simp
      simp [hz]
    obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
    obtain ⟨f,hf,hc⟩ := hs v hv hv'
    let L := LinearMap.ker f
    have hlt : W ⊓ L < W := lt_iff_le_not_le.mpr
      ⟨inf_le_left,fun h => hf (LinearMap.mem_ker.mp (h hv).2)⟩
    have hdim : finrank K ↥(W ⊓ L) < n :=
      hn ▸ Submodule.finrank_lt_finrank_of_lt hlt
    have hsm (b) : A b ⊓ L ≤ W ⊓ L := inf_le_inf_right _ (hw b)
    have hs' (u) (hu : u ∈ W ⊓ L) (h0 : u ≠ 0) :
        ∃ g : Dual K V, g u ≠ 0 ∧
          (univ.filter fun b => ¬ A b ⊓ L ≤ LinearMap.ker g).card ≤ 2 := by
      obtain ⟨g,hg,hh⟩ := hs u hu.1 h0
      refine ⟨g,hg,le_trans (card_le_card ?_) hh⟩
      intro b hb
      exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hb).2 (inf_le_left.trans h)⟩
    have ht := ih _ hdim _ _ hsm hs' rfl
    have step (b) :
        finrank K (A b) ≤ finrank K ↥(A b ⊓ L) + if ¬ A b ≤ L then 1 else 0 := by
      by_cases hb : A b ≤ L
      · rw [inf_eq_left.mpr hb, if_neg (not_not.mpr hb),add_zero]
      rw [if_pos hb]
      exact one_loss (A b) f
    have hu := sum_le_sum (s := univ) (fun b _ => step b)
    rw [sum_add_distrib,← card_filter] at hu
    change (univ.filter fun b => ¬ A b ≤ L).card ≤ 2 at hc
    omega

omit [Fintype I] in
/-- Surjectivity on a group gives independence on each part of it. -/
private theorem local_rank (a : I → Dual K V) (T : Finset I)
    (hf : ∀ y : I → K, ∃ x : V, ∀ i ∈ T, a i x = y i) :
    T.card ≤ finrank K (Submodule.span K (a '' (T : Set I))) := by
  let W := Submodule.span K (a '' (T : Set I))
  let g (i : T) : W := ⟨a i,Submodule.subset_span ⟨i,i.property,rfl⟩⟩
  let L : Dual K W →ₗ[K] (T → K) := LinearMap.pi fun i => Dual.eval K W (g i)
  have hsur : Function.Surjective L := by
    intro y
    obtain ⟨x,hx⟩ := hf (fun i => if h : i ∈ T then y ⟨i,h⟩ else 0)
    refine ⟨(Dual.eval K V x).comp W.subtype,funext fun i => ?_⟩
    change a i x = y i
    simpa only [dif_pos i.property] using hx i i.property
  haveI hw : FiniteDimensional K W := inferInstance
  haveI : FiniteDimensional K (Dual K W) :=
    Subspace.instModuleDualFiniteDimensional (K := K) (V := ↥W)
  have h := L.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,finrank_pi,Fintype.card_coe] at h
  exact h.trans_eq (Subspace.dual_finrank_eq (K := K) (V := ↥W))

omit [Fintype I] in
/-- Each group can specify all its values. Each basic change reaches at most two groups. -/
theorem local_density (a : I → Dual K V) (site : I → B)
    (free : ∀ b (y : I → K), ∃ x : V, ∀ i, site i = b → a i x = y i)
    (sparse : ∀ t : Dual K V, t ≠ 0 → ∃ x : V, t x ≠ 0 ∧
      ∃ U : Finset B, U.card ≤ 2 ∧ ∀ i, a i x ≠ 0 → site i ∈ U) (S : Finset I) :
    S.card ≤ 2 * finrank K (Submodule.span K (a '' (S : Set I))) := by
  let T (b) := S.filter fun i => site i = b
  let A (b) := Submodule.span K (a '' (T b : Set I))
  let W := Submodule.span K (a '' (S : Set I))
  have hT : (∑ b, (T b).card) = S.card := by
    simpa [T] using sum_card_fiberwise_eq_card_filter S univ site
  have hsub (b) : A b ≤ W :=
    Submodule.span_mono (Set.image_mono (show (T b : Set I) ⊆ S from filter_subset _ _))
  apply le_trans _ (block_bound W A hsub ?_)
  · rw [← hT]
    refine sum_le_sum fun b _ => local_rank a (T b) fun y => ?_
    obtain ⟨x,hx⟩ := free b y
    exact ⟨x,fun i hi => hx i (mem_filter.mp hi).2⟩
  intro t _ ht
  obtain ⟨x,hx,U,hc,hu⟩ := sparse t ht
  refine ⟨Dual.eval K V x,hx,le_trans (card_le_card ?_) hc⟩
  intro b hm
  have hb := (mem_filter.mp hm).2
  by_contra hn
  apply hb
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact LinearMap.mem_ker.mpr (by
    change a i x = 0
    by_contra h
    exact hn ((mem_filter.mp hi).2 ▸ hu i h))

local notation "𝔽" => ZMod 2

/-- Two changes avoid simultaneous zeros for all tests with the prescribed offsets. -/
theorem local_changes {X : Type} [AddCommGroup X] [Module 𝔽 X] [FiniteDimensional 𝔽 X]
    (a : I → Dual 𝔽 X) (site : I → B)
    (free : ∀ b (y : I → 𝔽), ∃ x : X, ∀ i, site i = b → a i x = y i)
    (sparse : ∀ t : Dual 𝔽 X, t ≠ 0 → ∃ x : X, t x ≠ 0 ∧
      ∃ U : Finset B, U.card ≤ 2 ∧ ∀ i, a i x ≠ 0 → site i ∈ U) (c d : I → 𝔽) :
    ∃ x y : X, ∀ i, a i x + c i = 1 ∨ a i y + d i = 1 := by
  have hr := local_density a site free sparse
  obtain ⟨p,q,h⟩ := two_bits (V := Dual 𝔽 X) a hr c d
  obtain ⟨x,rfl⟩ := (evalEquiv 𝔽 X).surjective p
  obtain ⟨y,rfl⟩ := (evalEquiv 𝔽 X).surjective q
  exact ⟨x,y,h⟩

#print axioms block_bound
#print axioms local_density
#print axioms local_changes

end RailBridge.Pairs
