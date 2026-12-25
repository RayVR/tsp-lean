import TurnCuts
import LevelRepair

/-!
# Two disjoint forests for a loss of common boundaries

Collapse all unselected components of one new color to one vertex.
Each initial color connects the parts. Each tree edge has a cut of paid
edges that meets its tree in that edge alone and meets the other tree.
-/

namespace RailBridge.Paired
open Finset Uniform Module
noncomputable section

variable {V E I : Type} [Fintype E] [Fintype I]

private theorem test_edges (M : (I → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2))
    (hin : Function.Injective M) :
    ∃ B : Finset E, B.card = Fintype.card I ∧
      (∀ p : E → ZMod 2, ∃ d, ∀ e ∈ B, M d e = p e) ∧
      ∀ d, d ≠ 0 → ∃ e ∈ B, M d e ≠ 0 := by
  classical
  let k (e : E) := (Fintype.equivFin E e).val
  have hi : Function.Injective k := Fin.val_injective.comp (Fintype.equivFin E).injective
  obtain ⟨B,hb,hm,hp⟩ := last_positions hi (LinearMap.range M)
  refine ⟨B,?_,fun p => ?_,fun d hd => ?_⟩
  · rw [hb,LinearMap.finrank_range_of_inj hin,finrank_pi]
  · obtain ⟨_,⟨d,rfl⟩,h⟩ := hp p
    exact ⟨d,h⟩
  have hn : M d ≠ 0 := fun h => hd ((injective_iff_map_eq_zero M).mp hin d h)
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hn
  obtain ⟨e,he,hmax⟩ := exists_max_image (univ.filter fun i => M d i ≠ 0) k
    ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  have hne := (mem_filter.mp he).2
  exact ⟨e,(hm e).mpr ⟨M d,⟨d,rfl⟩,hne,fun i h => hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩,hne⟩

variable [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : E → V × V} {x y : E → Bool} {P : Finset E}

omit [Fintype V] [DecidableEq V] in
private theorem choose_tree (f : (I → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2))
    (b : Bool) (F : Finset E)
    (hF : Spans G ((F ∩ color x b) ∪ Pᶜ) (color x b))
    (hc : ∀ d, d ≠ 0 →
      (∀ e, f d (G e).1 ≠ f d (G e).2 → e ∈ P) ∧
        ∃ e ∈ P, x e = b ∧ f d (G e).1 ≠ f d (G e).2) :
    ∃ B : Finset E, B.card = Fintype.card I ∧ B ⊆ F ∩ P ∩ color x b ∧
      (∀ p : E → ZMod 2, ∃ d, ∀ e ∈ B, f d (G e).1 - f d (G e).2 = p e) ∧
      ∀ d, d ≠ 0 → ∃ e ∈ B, f d (G e).1 ≠ f d (G e).2 := by
  classical
  let K := F ∩ P ∩ color x b
  let M : (I → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
    { toFun := fun d e => if e ∈ K then f d (G e).1 - f d (G e).2 else 0
      map_add' := by
        intro d c
        funext e
        by_cases h : e ∈ K <;> simp [h,add_sub_add_comm]
      map_smul' := by
        intro c d
        funext e
        by_cases h : e ∈ K <;> simp [h,mul_sub] }
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro d hd
    by_contra hn
    obtain ⟨hw,e,_,hb,hne⟩ := hc d hn
    let u (i) := decide (f d i = f d (G e).1)
    have he : u (G e).1 = u (G e).2 := by
      apply hF u _ e (by simp [color,hb])
      intro j hj
      by_cases h : f d (G j).1 = f d (G j).2
      · simp [u,h]
      have hp := hw j h
      obtain ⟨hj',hb'⟩ := mem_inter.mp ((mem_union.mp hj).resolve_right (by simp [hp]))
      have hk : j ∈ K := mem_inter.mpr ⟨mem_inter.mpr ⟨hj',hp⟩,hb'⟩
      exact (h (sub_eq_zero.mp (by simpa [M,hk] using congrFun hd j))).elim
    simp [u,hne.symm] at he
  obtain ⟨B,hb,hp,h⟩ := test_edges M hi
  have hsub : B ⊆ K := by
    obtain ⟨d,hd⟩ := hp (fun _ => 1)
    intro e he
    apply Classical.byContradiction
    intro hn
    have := hd e he
    simp [M,hn] at this
  refine ⟨B,hb,hsub,fun p => ?_,fun d hd => ?_⟩
  · obtain ⟨d,ht⟩ := hp p
    exact ⟨d,fun e he => by simpa [M,hsub he] using ht e he⟩
  obtain ⟨e,he,hne⟩ := h d hd
  exact ⟨e,he,by simpa [M,hsub he,sub_eq_zero] using hne⟩


/-- Select components of one new color that admit all parity tests.
Each initial color supplies a tree across these components and the rest.
The edges can come from sets that preserve the initial connections. -/
theorem turn_cut_trees {A : Finset (Bool × Finset V)} (k : Bool)
    (hc : ∀ i ∈ A, i.2 ∈ (clusters G (color y i.1 ∪ Pᶜ) univ).parts ∧ i.1 ≠ k)
    (hz : ∀ p : Bool × Finset V → ZMod 2, ∃ z : V → ZMod 2,
      (∀ b (f : V → ZMod 2), (∀ e, e ∉ P ∨ x e = b → f (G e).1 = f (G e).2) →
        ∑ v, z v * f v = 0) ∧ ∀ i ∈ A, (∑ v ∈ i.2, z v) = p i)
    (F : Bool → Finset E) (hF : ∀ b, Spans G ((F b ∩ color x b) ∪ Pᶜ) (color x b)) :
    ∃ B : Bool → Finset E,
      (∀ b, (B b).card = A.card ∧ B b ⊆ F b ∩ P ∩ color x b ∩ color y k) ∧
      (∀ b, ∀ e ∈ B b, ∃ u : V → Bool, u (G e).1 ≠ u (G e).2 ∧
        (∀ j, u (G j).1 ≠ u (G j).2 → j ∈ P ∧ y j = k ∧ (j ∈ B b → j = e)) ∧
        ∃ j ∈ B (!b), u (G j).1 ≠ u (G j).2) ∧
      ∀ d : A → ZMod 2, d ≠ 0 →
        let f (v) := ∑ i : A, if v ∈ i.val.2 then d i else 0
        ∀ b, ∃ e ∈ B b, f (G e).1 ≠ f (G e).2 := by
  classical
  let f : (A → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
    { toFun := fun d v => ∑ i : A, if v ∈ i.val.2 then d i else 0
      map_add' := by
        intro d a
        funext v
        rw [Pi.add_apply,← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split <;> simp
      map_smul' := by
        intro c d
        funext v
        simp [mul_sum,mul_ite] }
  have hcross (d : A → ZMod 2) (hd : d ≠ 0) :=
    turn_cut_crossing (fun i hi => (hc i hi).1) hz d hd
  have hcut (d) (e) (he : f d (G e).1 ≠ f d (G e).2) : e ∈ P ∧ y e = k := by
    have hd : d ≠ 0 := fun h => he (by simp [h])
    obtain ⟨hp,i,_,hy,_⟩ := (hcross d hd).1 e he
    exact ⟨hp,(show ∀ a c t : Bool, a ≠ t → t ≠ c → a = c by decide)
      _ _ _ hy (hc i.val i.property).2⟩
  choose B hb hs hp hh using fun b => choose_tree f b (F b) (hF b)
    (fun d hd => ⟨fun e he => (hcut d e he).1,(hcross d hd).2 b⟩)
  have hlink (b) (e) (he : e ∈ B b) :
      ∃ d, f d (G e).1 ≠ f d (G e).2 ∧
        (∀ j ∈ B b, j ≠ e → f d (G j).1 = f d (G j).2) := by
    obtain ⟨d,hd⟩ := hp b (Pi.single e 1)
    refine ⟨d,fun hn => ?_,fun j hj hne => ?_⟩
    · have := hd e he
      simp [hn] at this
    exact sub_eq_zero.mp (by simpa [Pi.single_apply,hne] using hd j hj)
  refine ⟨B,fun b => ⟨by simpa using hb b,fun e he => ?_⟩,fun b e he => ?_,fun d hd b => hh b d hd⟩
  · obtain ⟨d,hd,_⟩ := hlink b e he
    exact mem_inter.mpr ⟨hs b he,by simp [color,(hcut d e hd).2]⟩
  obtain ⟨d,hd,hj⟩ := hlink b e he
  let u (v) := decide (f d v = 0)
  have hu (j) : u (G j).1 ≠ u (G j).2 ↔ f d (G j).1 ≠ f d (G j).2 := by
    unfold u
    generalize f d (G j).1 = a
    generalize f d (G j).2 = c
    fin_cases a <;> fin_cases c <;> simp
  refine ⟨u,(hu e).mpr hd,fun j hn => ?_,?_⟩
  · have hne := (hu j).mp hn
    exact ⟨(hcut _ _ hne).1,(hcut _ _ hne).2,fun h =>
      by_contra fun h' => hne (hj j h h')⟩
  obtain ⟨j,hj,hne⟩ := hh (!b) d (fun h => hd (by simp [h]))
  exact ⟨j,hj,(hu j).mpr hne⟩

#print axioms turn_cut_trees
end
end RailBridge.Paired
