import ConnectedFlowPair

/-!
# A bit of a class name along a path

At a cubic vertex the three pairs of names form a triangle.
If a bit agrees across each pair, it has one value on that triangle.
This value passes along an edge set with two odd ends.
-/

namespace RailBridge.CycleClasses

open Finset Binary Paired

local notation "𝔽" => ZMod 2

variable {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a b : E → A} {r s : V}

omit [DecidableEq E] in
/-- A sum of even classes with binary coefficients is a binary flow. -/
theorem sum_of_classes [Fintype A] [DecidableEq A]
    (hd : ∀ e, a e ≠ b e)
    (h : ∀ j, Flow g (fun e => if a e = j ∨ b e = j then 1 else 0)) (t : A → 𝔽) :
    Flow g (fun e => t (a e) + t (b e)) := by
  apply Turns.flow_stars.mpr
  intro v
  have hu (e) : t (a e) + t (b e) = ∑ j, t j *
      (if a e = j ∨ b e = j then 1 else 0) := by
    have hi (j) : t j * (if a e = j ∨ b e = j then 1 else 0) =
        (if a e = j then t j else 0) + (if b e = j then t j else 0) := by
      by_cases ha : a e = j
      · subst j; simp [Ne.symm (hd e)]
      by_cases hb : b e = j <;> simp [ha,hb]
    simp_rw [hi]
    simp [sum_add_distrib]
  simp_rw [hu]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => by rw [← mul_sum,Turns.flow_stars.mp (h j) v,mul_zero]

/-- Two different values would each need at least two edges in a star of size three. -/
theorem names_at_vertex
    (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    {v : V} (hv : (star g v).card = 3)
    (t : A → 𝔽) (ht : ∀ e ∈ star g v, t (a e) = t (b e))
    {i j : E} (hi : i ∈ star g v) (hj : j ∈ star g v) : t (a i) = t (a j) := by
  classical
  let D (x : E) := (star g v).filter fun e => t (a e) = t (a x)
  have large (x) (hx : x ∈ star g v) : 2 ≤ (D x).card := by
    by_contra! hsmall
    let f (z : A) : 𝔽 := if z = a x then 1 else 0
    have hz := Turns.flow_stars.mp (h f) v
    rw [sum_eq_single_of_mem x hx] at hz
    · simp [f,Ne.symm (hd x)] at hz
    intro y hy hn
    have hne : t (a y) ≠ t (a x) := by
      intro he
      exact hn (card_le_one_iff.mp (show (D x).card ≤ 1 by omega)
        (mem_filter.mpr ⟨hy,he⟩) (mem_filter.mpr ⟨hx,rfl⟩))
    have h1 : a y ≠ a x := fun he => hne (congrArg t he)
    have h2 : b y ≠ a x := fun he => hne ((ht y hy).trans (congrArg t he))
    simp [f,h1,h2]
  refine by_contra fun hn => ?_
  have hd' : Disjoint (D i) (D j) := disjoint_left.mpr fun _ hx hy =>
    hn ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hu := card_le_card (show D i ∪ D j ⊆ star g v from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint hd',hv] at hu
  have := large i hi
  have := large j hj
  omega

omit [DecidableEq E] in
theorem sum_stars (g : E → V × V) (x : E → 𝔽) :
    ∑ v, ∑ e ∈ star g v, x e = 0 := by
  simpa [Binary.diff] using star_boundary (g := g) x (fun _ => 1)

private theorem interior_names (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    {v : V} (hv : (star g v).card = 3)
    (t : A → 𝔽) {U : Finset E} (hu : U ⊆ star g v) (he : Even U.card)
    (ht : ∀ e ∈ U, t (a e) = t (b e)) : ∑ e ∈ U, t (a e) = 0 := by
  rcases U.eq_empty_or_nonempty with hu'|⟨i,hi⟩
  · simp [hu']
  have hone : (star g v \ U).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hu
    have := card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
    obtain ⟨k,hk⟩ := he
    omega
  have hc (e) (hmem : e ∈ star g v) : t (a e) = t (b e) := by
    by_cases hin : e ∈ U
    · exact ht e hin
    have hz := Turns.flow_stars.mp (h t) v
    rw [sum_eq_single_of_mem e hmem] at hz
    · exact (show ∀ a b : 𝔽, a+b = 0 → a = b by decide) _ _ hz
    intro y hy hn
    have hy' : y ∈ U := by
      refine by_contra fun hn' => hn ?_
      exact card_le_one_iff.mp hone (mem_sdiff.mpr ⟨hy,hn'⟩) (mem_sdiff.mpr ⟨hmem,hin⟩)
    simp [ht y hy',CharTwo.add_self_eq_zero]
  rw [sum_congr rfl (g := fun _ => t (a i))
    (fun e hmem => names_at_vertex hd h hv t hc (hu hmem) (hu hi)),sum_const,
    nsmul_eq_mul,ZMod.eq_zero_iff_even.mpr he,zero_mul]

/-- If the two names agree on one bit throughout an arm, that bit agrees at its ends. -/
theorem names_on_arm (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    (hc : ∀ v, (star g v).card = 3) (hne : r ≠ s)
    {U : Finset E} {x y : E} (hx : star g r ∩ U = {x}) (hy : star g s ∩ U = {y})
    (he : ∀ v, v ≠ r → v ≠ s → Even (star g v ∩ U).card)
    (t : A → 𝔽) (ht : ∀ e ∈ U, t (a e) = t (b e)) : t (a x) = t (a y) := by
  have hz := sum_stars g (fun e => if e ∈ U then t (a e) else 0)
  have hu (v) : (star g v).filter (fun e => e ∈ U) = star g v ∩ U := by ext; simp
  simp_rw [← sum_filter,hu] at hz
  have hv := sum_subset (s₁ := {r,s}) (s₂ := univ) (subset_univ _)
    (f := fun v => ∑ e ∈ star g v ∩ U, t (a e)) (by
      intro v _ hv
      simp at hv
      exact interior_names hd h (hc v) t inter_subset_left (he v hv.1 hv.2)
        (fun e h => ht e (mem_inter.mp h).2))
  rw [← hv,sum_pair hne,hx,hy,sum_singleton,sum_singleton] at hz
  exact (show ∀ a b : 𝔽, a+b = 0 → a = b by decide) _ _ hz

#print axioms sum_of_classes
#print axioms names_on_arm

end RailBridge.CycleClasses
