import TurnBoundary

/-!
# Independent cuts that account for a change in repair rank

Use the initial common boundaries on components of the new coloring.
The tests can omit one component of each color. Select an independent
family of the tests. Its size, less the size for the reverse change,
equals the increase in the repair deficit.
-/

namespace RailBridge.Paired
open Finset Uniform Module
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : E → V × V} {X P : Finset E} {z : V → ZMod 2}

/-- In one color the component through a specified vertex can be omitted. -/
private theorem component_parity (hz : ∑ v, z v = 0) (o : V) :
    (∀ C ∈ (clusters G X univ).parts, o ∉ C → ∑ v ∈ C, z v = 0) ↔
      ∀ f : V → ZMod 2, (∀ e ∈ X, f (G e).1 = f (G e).2) → ∑ v, z v * f v = 0 := by
  classical
  let D := clusters G X univ
  constructor
  · intro h f hf
    have h0 : ∑ v, z v * (f v - f o) = 0 := by
      have hmaps : ∀ v ∈ (univ : Finset V), D.part v ∈ D.parts :=
        fun _ hv => D.part_mem.mpr hv
      rw [← sum_fiberwise_of_maps_to (g := D.part) hmaps]
      apply sum_eq_zero
      intro C hC
      have he : univ.filter (fun v => D.part v = C) = C := by
        ext v
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨fun hv => hv ▸ D.mem_part (mem_univ v),fun hv => D.part_eq_of_mem hC hv⟩
      rw [he]
      obtain ⟨v,hv⟩ := D.nonempty_of_mem_parts hC
      have hc (u) (hu : u ∈ C) : f u = f v := by
        have h' : u ∈ (clusters G X univ).part v := by
          change u ∈ D.part v
          rw [D.part_eq_of_mem hC hv]
          exact hu
        have hr := (mem_part.mp h').2.2
        have := hr (fun i => decide (f i = f v)) (fun e he => by
          simp [hf e (mem_inter.mp he).1])
        simpa using this
      rw [sum_congr rfl (fun u hu => congrArg (fun t => z u * (t - f o)) (hc u hu)),← sum_mul]
      by_cases ho : o ∈ C
      · simp [hc o ho]
      rw [h C hC ho,zero_mul]
    simpa [mul_sub,sum_sub_distrib,← sum_mul,hz] using h0
  intro h C hC _
  have hd := (mem_clusters.mp hC).2.2.2
  have hf (e) (he : e ∈ X) : (G e).1 ∈ C ↔ (G e).2 ∈ C := by
    by_contra hn
    exact disjoint_left.mp hd he (mem_across.mpr ⟨mem_univ _,mem_univ _,hn⟩)
  have h' := h (fun v => if v ∈ C then 1 else 0)
    fun e he => by simp [hf e he]
  simpa [mul_ite,← sum_filter,filter_mem_eq_inter] using h'

omit [DecidableEq V] in
private theorem rank_tests {I : Type} [Fintype I] (U W : Submodule (ZMod 2) (V → ZMod 2))
    (M : U →ₗ[ZMod 2] (I → ZMod 2)) (h : ∀ z : U, M z = 0 ↔ z.val ∈ W) :
    ∃ A : Finset I, A.card + finrank (ZMod 2) ↥(U ⊓ W) = finrank (ZMod 2) U ∧
      ∀ p : I → ZMod 2, ∃ z : U, ∀ i ∈ A, M z i = p i := by
  classical
  have hk : (LinearMap.ker M).map U.subtype = U ⊓ W := by
    ext z
    rw [Submodule.mem_map,Submodule.mem_inf]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,(h z).mp (LinearMap.mem_ker.mp hz)⟩
    rintro ⟨hu,hw⟩
    exact ⟨⟨z,hu⟩,LinearMap.mem_ker.mpr ((h _).mpr hw),rfl⟩
  have hd : finrank (ZMod 2) ↥(U ⊓ W) = finrank (ZMod 2) (LinearMap.ker M) := by
    rw [← hk,Submodule.finrank_map_subtype_eq]
  let k (i : I) := (Fintype.equivFin I i).val
  have hi : Function.Injective k := Fin.val_injective.comp (Fintype.equivFin I).injective
  obtain ⟨A,ha,_,hp⟩ := last_positions hi (LinearMap.range M)
  refine ⟨A,by rw [ha,hd,LinearMap.finrank_range_add_finrank_ker],fun p => ?_⟩
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := hp p
  exact ⟨z,hz⟩


variable [Nonempty V]

/-- Each selected component can have either parity on a common boundary
of the first row. All choices can be made at the same time. The selected
components omit a specified vertex in each color of the second row. -/
theorem turn_cut_tests (hall : Connected G univ) (P : Finset E) (T : Finset V) (o : Bool → V) :
    ∃ A : (E → Bool) → (E → Bool) → Finset (Bool × Finset V),
      (∀ x y i, i ∈ A x y →
        i.2 ∈ (clusters G (color y i.1 ∪ Pᶜ) univ).parts ∧ o i.1 ∉ i.2) ∧
      (∀ x y (p : Bool × Finset V → ZMod 2), ∃ z : V → ZMod 2,
        (∀ v ∉ T, z v = 0) ∧
        (∀ b (f : V → ZMod 2), (∀ e, e ∉ P ∨ x e = b → f (G e).1 = f (G e).2) →
          ∑ v, z v * f v = 0) ∧ ∀ i ∈ A x y, (∑ v ∈ i.2, z v) = p i) ∧
      ∀ x y (σ : V → Bool), (∀ v ∉ T, ∀ e ∈ star G v, y e = (x e != σ v)) →
        (∑ b, repairRank G (color x b) P) + (A x y).card =
          (∑ b, repairRank G (color y b) P) + (A y x).card := by
  classical
  obtain ⟨U,hu,_,hr⟩ := turn_rank hall P T
  let C (y : E → Bool) (i : Bool × Finset V) :=
    i.2 ∈ (clusters G (color y i.1 ∪ Pᶜ) univ).parts ∧ o i.1 ∉ i.2
  let M (x y : E → Bool) : U x →ₗ[ZMod 2] (Bool × Finset V → ZMod 2) :=
    { toFun := fun z i => if C y i then ∑ v ∈ i.2, z.val v else 0
      map_add' := by
        intro a b
        funext i
        by_cases h : C y i <;> simp [h,sum_add_distrib]
      map_smul' := by
        intro c a
        funext i
        by_cases h : C y i <;> simp [h,mul_sum] }
  have hker (x y) (z : U x) : M x y z = 0 ↔ z.val ∈ U y := by
    obtain ⟨ht,hz⟩ := (hu x _).mp z.property
    have h₀ : ∑ v, z.val v = 0 := by simpa using hz true (fun _ => 1) (by simp)
    have htest (b) :
        (∀ S, C y (b,S) → ∑ v ∈ S, z.val v = 0) ↔
          ∀ f : V → ZMod 2, (∀ e, e ∉ P ∨ y e = b → f (G e).1 = f (G e).2) →
            ∑ v, z.val v * f v = 0 := by
      simpa only [C,and_imp,mem_union,color,mem_filter,mem_univ,true_and,mem_compl,or_comm]
        using component_parity (G := G) (X := color y b ∪ Pᶜ) h₀ (o b)
    rw [hu,and_iff_right ht]
    constructor
    · intro h b
      exact (htest b).mp fun S hs => by simpa [M,hs] using congrFun h (b,S)
    intro h
    funext i
    obtain ⟨b,S⟩ := i
    by_cases hs : C y (b,S)
    · simpa [M,hs] using (htest b).mpr (h b) S hs
    simp [M,hs]
  choose A ha hp using fun x y => rank_tests _ _ (M x y) (hker x y)
  have hc (x y) (i) (hi : i ∈ A x y) : C y i := by
    obtain ⟨z,hz⟩ := hp x y (fun _ => 1)
    by_contra hn
    simpa [M,hn] using hz i hi
  refine ⟨A,hc,fun x y p => ?_,fun x y σ ht => ?_⟩
  · obtain ⟨z,hz⟩ := hp x y p
    obtain ⟨ht,hz'⟩ := (hu x _).mp z.property
    exact ⟨z.val,ht,hz',fun i hi => by simpa [M,hc _ _ i hi] using hz i hi⟩
  have hx := ha x y
  have hy := ha y x
  rw [inf_comm] at hy
  have := hr x y σ ht
  omega

#print axioms turn_cut_tests


omit [Nonempty V] in
/-- Each nonzero sum of the selected component labels cuts a paid edge
of each initial color. The cut can use components of different new colors. -/
theorem turn_cut_crossing {A : Finset (Bool × Finset V)} {x y : E → Bool}
    (hc : ∀ i ∈ A, i.2 ∈ (clusters G (color y i.1 ∪ Pᶜ) univ).parts)
    (hz : ∀ p : Bool × Finset V → ZMod 2, ∃ z : V → ZMod 2,
      (∀ b (f : V → ZMod 2), (∀ e, e ∉ P ∨ x e = b → f (G e).1 = f (G e).2) →
        ∑ v, z v * f v = 0) ∧ ∀ i ∈ A, (∑ v ∈ i.2, z v) = p i)
    (d : A → ZMod 2) (hd : d ≠ 0) :
    let f (v) := ∑ i : A, if v ∈ i.val.2 then d i else 0
    (∀ e, f (G e).1 ≠ f (G e).2 → e ∈ P ∧
      ∃ i : A, d i ≠ 0 ∧ y e ≠ i.val.1 ∧ ¬ ((G e).1 ∈ i.val.2 ↔ (G e).2 ∈ i.val.2)) ∧
      ∀ b, ∃ e ∈ P, x e = b ∧ f (G e).1 ≠ f (G e).2 := by
  classical
  intro f
  have he (e) (hne : f (G e).1 ≠ f (G e).2) : e ∈ P ∧
      ∃ i : A, d i ≠ 0 ∧ y e ≠ i.val.1 ∧ ¬ ((G e).1 ∈ i.val.2 ↔ (G e).2 ∈ i.val.2) := by
    obtain ⟨i,hi,hcut⟩ : ∃ i : A, d i ≠ 0 ∧
        ¬ ((G e).1 ∈ i.val.2 ↔ (G e).2 ∈ i.val.2) := by
      by_contra! h
      apply hne
      apply sum_congr rfl
      intro j _
      by_cases hj : d j = 0
      · simp [hj]
      simp [h j hj]
    have hdis := (mem_clusters.mp (hc i.val i.property)).2.2.2
    have hn (h : e ∈ color y i.val.1 ∪ Pᶜ) : False :=
      disjoint_left.mp hdis h (mem_across.mpr ⟨mem_univ _,mem_univ _,hcut⟩)
    exact ⟨by_contra fun h => hn (mem_union_right _ (mem_compl.mpr h)),i,hi,
      fun h => hn (mem_union_left _ (by simp [color,h])),hcut⟩
  refine ⟨he,fun b => ?_⟩
  by_contra! h
  have hf (e) (hh : e ∉ P ∨ x e = b) : f (G e).1 = f (G e).2 := by
    by_contra hn
    have hp := (he e hn).1
    exact hn (h e hp (hh.resolve_left (not_not.mpr hp)))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  obtain ⟨z,hm,hp⟩ := hz (Pi.single i.val 1)
  have hsum := hm b f hf
  unfold f at hsum
  simp only [mul_sum] at hsum
  rw [sum_comm] at hsum
  have hterm (j : A) :
      (∑ v, z v * (if v ∈ j.val.2 then d j else 0)) =
        (Pi.single i.val 1 : Bool × Finset V → ZMod 2) j.val * d j := by
    rw [← hp j.val j.property,sum_mul]
    simp [mul_ite,← sum_filter,filter_mem_eq_inter]
  simp_rw [hterm] at hsum
  rw [sum_eq_single_of_mem i (mem_univ _)] at hsum
  · exact hi (by simpa using hsum)
  intro j _ hji
  have hn : j.val ≠ i.val := fun h => hji (Subtype.ext h)
  simp [Pi.single_apply,hn]

#print axioms turn_cut_crossing


end
end RailBridge.Paired
