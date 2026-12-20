import FlowRank
import Mathlib.Order.Partition.Finpartition

/-!
# Components and edge events

The graph can have parallel edges and loops.
A set of vertices gives an induced subgraph. The cut of the set excludes loops.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

def inside (g : E → V × V) (U : Finset V) : Finset E :=
  univ.filter fun e => (g e).1 ∈ U ∧ (g e).2 ∈ U

def border (g : E → V × V) (U : Finset V) : Finset E :=
  univ.filter fun e => ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U)

omit [Fintype V] [DecidableEq E] in
/-- Every cut in an even graph has even size. -/
theorem even_border (hEv : EvenState g univ) (A : Finset V) : Even (border g A).card := by
  have h : ((border g A).card : ZMod 2) = 0 := by
    have h' := hEv (fun i => if i ∈ A then 1 else 0)
    rw [← h', border, ← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases h1 : (g i).1 ∈ A <;> by_cases h2 : (g i).2 ∈ A <;> simp [h1, h2]
    decide
  exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h)

#print axioms even_border

def across (g : E → V × V) (U A : Finset V) : Finset E :=
  inside g U ∩ border g A

def Wide (g : E → V × V) : Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ univ →
    6 ≤ (border g U).card ∧ Even (border g U).card

def paths (g : E → V × V) (X : Finset E) (U : Finset V) : Setoid V where
  r v u := ∀ f : V → Bool, (∀ e ∈ X ∩ inside g U, f (g e).1 = f (g e).2) → f v = f u
  iseqv := ⟨fun _ _ _ => rfl, fun h f hf => (h f hf).symm, fun h k f hf => (h f hf).trans (k f hf)⟩

def clusters (g : E → V × V) (X : Finset E) (U : Finset V) : Finpartition U := by
  classical
  exact Finpartition.ofSetSetoid (paths g X U) U

def Joins (g : E → V × V) (X : Finset E) (U : Finset V) : Prop :=
  ∀ v ∈ U, ∀ u ∈ U, (paths g X U).r v u

def mass (w : Finset E → ℝ) (P : Finset E → Prop) : ℝ := by
  classical
  exact ∑ X : Finset E, if P X then w X else 0

def VoidLaw (g : E → V × V) (w : Finset E → ℝ) : Prop :=
  (∀ X, 0 ≤ w X) ∧ ∑ X, w X = 1 ∧
  ∀ D : Finset E, (∀ e ∈ D, (g e).1 ≠ (g e).2) →
    mass w (fun X => Disjoint X D) =
      2 ^ (clusters g (univ \ D) univ).parts.card / 2 ^ (D.card + 1)

def excess (g : E → V × V) (w : Finset E → ℝ) (U : Finset V) : ℝ :=
  ∑ X, w X * (((clusters g X U).parts.card : ℝ) - 1)

omit [Fintype V] [DecidableEq E] in
@[simp] theorem mem_inside {e : E} :
    e ∈ inside g U ↔ (g e).1 ∈ U ∧ (g e).2 ∈ U := by simp [inside]

omit [Fintype V] [DecidableEq E] in
@[simp] theorem mem_border {e : E} :
    e ∈ border g U ↔ ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) := by simp [border]

omit [Fintype V] in
@[simp] theorem mem_across {e : E} :
    e ∈ across g U A ↔ (g e).1 ∈ U ∧ (g e).2 ∈ U ∧ ¬ ((g e).1 ∈ A ↔ (g e).2 ∈ A) := by
  simp [across, and_assoc]

omit [Fintype V] in
theorem mem_part {u v : V} :
    u ∈ (clusters g X U).part v ↔ v ∈ U ∧ u ∈ U ∧ (paths g X U).r v u := by
  classical
  exact Finpartition.mem_part_ofSetSetoid_iff_rel _


end
end RailBridge.Uniform

/-!
# Cluster parts and joins

Each component is connected and has no selected edge to the exterior.
A set is connected if each nonempty proper subset has a selected edge to the other side.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] in
private lemma mem_iff_of_paths {u v : V}
    (hdisj : Disjoint X (across g U A)) (hr : (paths g X U).r v u) :
    v ∈ A ↔ u ∈ A := by
  have hf := hr (fun x => decide (x ∈ A)) fun e he => by
    obtain ⟨heX, heU⟩ := mem_inter.mp he
    obtain ⟨h1, h2⟩ := mem_inside.mp heU
    have hnot : e ∉ across g U A := disjoint_left.mp hdisj heX
    have hiff : (g e).1 ∈ A ↔ (g e).2 ∈ A := by
      by_contra hne
      exact hnot (mem_across.mpr ⟨h1, h2, hne⟩)
    simp [hiff]
  simpa using hf

omit [Fintype V] in
private lemma paths_of_subset {u v : V}
    (hsub : A ⊆ U) (hr : (paths g X A).r v u) :
    (paths g X U).r v u :=
  fun f hf => hr f fun e he =>
    hf e (mem_inter.mpr ⟨(mem_inter.mp he).1,
      mem_inside.mpr ⟨hsub (mem_inside.mp (mem_inter.mp he).2).1,
        hsub (mem_inside.mp (mem_inter.mp he).2).2⟩⟩)

omit [Fintype V] in
theorem mem_clusters :
    A ∈ (clusters g X U).parts ↔
      A.Nonempty ∧ A ⊆ U ∧ Joins g X A ∧ Disjoint X (across g U A) := by
  constructor
  · intro hA
    have hne : A.Nonempty := (clusters g X U).nonempty_of_mem_parts hA
    have hsub : A ⊆ U := (clusters g X U).le hA
    have hpart : ∀ v ∈ A, (clusters g X U).part v = A := fun v hv =>
      (clusters g X U).part_eq_of_mem hA hv
    have hdisj : Disjoint X (across g U A) := by
      rw [disjoint_left]
      intro e heX heA
      obtain ⟨h1U, h2U, hneA⟩ := mem_across.mp heA
      obtain ⟨v₀, hv₀⟩ := hne
      have hv₀U : v₀ ∈ U := hsub hv₀
      have heRel : (paths g X U).r (g e).1 (g e).2 := fun f hf =>
        hf e (mem_inter.mpr ⟨heX, mem_inside.mpr ⟨h1U, h2U⟩⟩)
      have hiff : (g e).1 ∈ A ↔ (g e).2 ∈ A := by
        rw [← hpart v₀ hv₀, mem_part, mem_part]
        exact ⟨fun ⟨_, _, h⟩ => ⟨hv₀U, h2U, (paths g X U).iseqv.trans h heRel⟩,
          fun ⟨_, _, h⟩ => ⟨hv₀U, h1U, (paths g X U).iseqv.trans h ((paths g X U).iseqv.symm heRel)⟩⟩
      exact hneA hiff
    have hjoins : Joins g X A := by
      intro v hv u hu f hf
      let f' : V → Bool := fun x => if x ∈ A then f x else false
      have hf' : ∀ e ∈ X ∩ inside g U, f' (g e).1 = f' (g e).2 := by
        intro e he
        obtain ⟨heX, heU⟩ := mem_inter.mp he
        obtain ⟨h1U, h2U⟩ := mem_inside.mp heU
        have hiff : (g e).1 ∈ A ↔ (g e).2 ∈ A := by
          by_contra hneA
          exact disjoint_left.mp hdisj heX (mem_across.mpr ⟨h1U, h2U, hneA⟩)
        by_cases h1A : (g e).1 ∈ A
        · have h2A : (g e).2 ∈ A := hiff.mp h1A
          simpa [f', h1A, h2A] using hf e (mem_inter.mpr ⟨heX, mem_inside.mpr ⟨h1A, h2A⟩⟩)
        · have h2A : (g e).2 ∉ A := fun h => h1A (hiff.mpr h)
          simp [f', h1A, h2A]
      have hvu : (paths g X U).r v u := by
        have hu' : u ∈ (clusters g X U).part v := by rwa [hpart v hv]
        exact (mem_part.mp hu').2.2
      simpa [f', hv, hu] using hvu f' hf'
    exact ⟨hne, hsub, hjoins, hdisj⟩
  · rintro ⟨⟨v, hv⟩, hsub, hjoins, hdisj⟩
    have hvU : v ∈ U := hsub hv
    have hEq : A = (clusters g X U).part v := by
      ext u
      rw [mem_part]
      constructor
      · intro hu
        exact ⟨hvU, hsub hu, paths_of_subset hsub (hjoins v hv u hu)⟩
      · rintro ⟨_, _, hvu⟩
        exact (mem_iff_of_paths hdisj hvu).mp hv
    rw [hEq]
    exact ((clusters g X U).part_mem).mpr hvU

omit [Fintype V] in
theorem joins_iff (hn : U.Nonempty) :
    Joins g X U ↔ (clusters g X U).parts.card = 1 := by
  constructor
  · intro hJ
    have hU : U ∈ (clusters g X U).parts := by
      refine mem_clusters.mpr ⟨hn, Subset.rfl, hJ, ?_⟩
      rw [disjoint_left]
      intro e _ he
      obtain ⟨h1, h2, hne⟩ := mem_across.mp he
      exact hne ⟨fun _ => h2, fun _ => h1⟩
    have hEq : (clusters g X U).parts = {U} := by
      ext A
      simp only [mem_singleton]
      constructor
      · intro hA
        obtain ⟨v, hv⟩ := (clusters g X U).nonempty_of_mem_parts hA
        have hvU : v ∈ U := (clusters g X U).le hA hv
        exact (clusters g X U).eq_of_mem_parts hA hU hv hvU
      · rintro rfl
        exact hU
    simp [hEq]
  · intro hcard
    obtain ⟨A, hA⟩ := card_eq_one.mp hcard
    have hsup : A = U := by
      have h := (clusters g X U).sup_parts
      rw [hA, sup_singleton] at h
      exact h
    have hU : U ∈ (clusters g X U).parts := by
      rw [hA, mem_singleton]
      exact hsup.symm
    exact (mem_clusters.mp hU).2.2.1

omit [Fintype V] in
theorem joins_mono (h : Joins g X U) (hle : X ⊆ D) : Joins g D U :=
  fun v hv u hu f hf =>
    h v hv u hu f fun e he =>
      hf e (mem_inter.mpr ⟨hle (mem_inter.mp he).1, (mem_inter.mp he).2⟩)

omit [Fintype V] in
theorem joins_iff_cut :
    Joins g X U ↔ ∀ A, A.Nonempty → A ⊂ U → ¬ Disjoint X (across g U A) := by
  constructor
  · intro hJ A hAne hAU hdisj
    obtain ⟨v, hv⟩ := hAne
    obtain ⟨u, huU, huA⟩ := exists_of_ssubset hAU
    exact huA ((mem_iff_of_paths hdisj (hJ v (hAU.subset hv) u huU)).mp hv)
  · intro hcut v hv u hu
    have hpart : (clusters g X U).part v ∈ (clusters g X U).parts :=
      ((clusters g X U).part_mem).mpr hv
    obtain ⟨hne, hsub, hJ, hdisj⟩ := mem_clusters.mp hpart
    have hEq : (clusters g X U).part v = U :=
      hsub.eq_or_ssubset.resolve_right fun hss => hcut _ hne hss hdisj
    rw [← hEq] at hv hu ⊢
    exact hJ v hv u hu

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.mem_clusters
#print axioms RailBridge.Uniform.joins_iff
#print axioms RailBridge.Uniform.joins_mono
#print axioms RailBridge.Uniform.joins_iff_cut

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {U A : Finset V} {w : Finset E → ℝ}

theorem absent_part (w : Finset E → ℝ) (h : ¬ (A.Nonempty ∧ Joins g univ A)) :
    mass w (fun X => A ∈ (clusters g X U).parts) = 0 := by
  classical
  refine sum_eq_zero fun X _ => if_neg fun hc => h ?_
  exact ⟨(mem_clusters.mp hc).1, joins_mono (mem_clusters.mp hc).2.2.1 (subset_univ X)⟩

omit [DecidableEq E] in
theorem mass_nonneg (hw : ∀ X, 0 ≤ w X) (P : Finset E → Prop) : 0 ≤ mass w P := by
  classical
  unfold mass
  exact sum_nonneg fun X _ => ite_nonneg (hw X) le_rfl

theorem minimum_internal (g : E → V × V) (hk : 2 ≤ U.card) :
    ∃ A : Finset V, A.Nonempty ∧ A ⊂ U ∧
      ∀ B : Finset V, B.Nonempty → B ⊂ U → (across g U A).card ≤ (across g U B).card := by
  classical
  let F := U.powerset.filter fun A => A.Nonempty ∧ A ⊂ U
  have hF : F.Nonempty := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card by omega)
    have hs : ({v} : Finset V) ⊆ U := singleton_subset_iff.mpr hv
    exact ⟨{v},mem_filter.mpr ⟨mem_powerset.mpr hs,singleton_nonempty _,
      hs, fun h => by have h' := card_le_card h; rw [card_singleton] at h'; omega⟩⟩
  obtain ⟨A,ha,hmin⟩ := exists_min_image F (fun B => (across g U B).card) hF
  exact ⟨A,(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2,
    fun B hn hb => hmin B (mem_filter.mpr ⟨mem_powerset.mpr hb.1,hn,hb⟩)⟩

end
end RailBridge.Uniform

/-!
# Cluster merge

Each component is a subset of a component of the larger graph.
An edge between distinct components decreases the number of components.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] in
private lemma clusters_le (h : X ⊆ D) : clusters g X U ≤ clusters g D U := by
  intro B hB
  obtain ⟨v, hv⟩ := (clusters g X U).nonempty_of_mem_parts hB
  have hvU : v ∈ U := (clusters g X U).le hB hv
  refine ⟨(clusters g D U).part v, ((clusters g D U).part_mem).mpr hvU, ?_⟩
  intro u hu
  have hpart : (clusters g X U).part v = B := (clusters g X U).part_eq_of_mem hB hv
  rw [← hpart, mem_part] at hu
  rw [mem_part]
  exact ⟨hu.1, hu.2.1, fun f hf => hu.2.2 f fun e he =>
    hf e (mem_inter.mpr ⟨h (mem_inter.mp he).1, (mem_inter.mp he).2⟩)⟩

omit [Fintype V] in
private lemma exists_surj_coarsen {P Q : Finpartition U} (hPQ : P ≤ Q) :
    ∃ f : P.parts → Q.parts, Function.Surjective f ∧
      ∀ (B : P.parts) {v : V}, v ∈ B.1 → (f B).1 = Q.part v := by
  refine ⟨fun B => ⟨(hPQ B.2).choose, (hPQ B.2).choose_spec.1⟩, ?_, ?_⟩
  · intro ⟨C, hC⟩
    obtain ⟨v, hv⟩ := Q.nonempty_of_mem_parts hC
    have hvU : v ∈ U := Q.le hC hv
    have hp : P.part v ∈ P.parts := P.part_mem.mpr hvU
    refine ⟨⟨P.part v, hp⟩, Subtype.ext ?_⟩
    exact Q.eq_of_mem_parts (hPQ hp).choose_spec.1 hC
      ((hPQ hp).choose_spec.2 (P.mem_part hvU)) hv
  · intro B v hv
    exact (Q.part_eq_of_mem (hPQ B.2).choose_spec.1 ((hPQ B.2).choose_spec.2 hv)).symm

omit [Fintype V] in
theorem join_edge {e : E} (he : e ∈ inside g U)
    (hd : (clusters g X U).part (g e).1 ≠ (clusters g X U).part (g e).2) :
    (clusters g (insert e X) U).parts.card < (clusters g X U).parts.card := by
  obtain ⟨h1U, h2U⟩ := mem_inside.mp he
  obtain ⟨f, hsurj, hfv⟩ := exists_surj_coarsen (clusters_le (g := g) (U := U) (subset_insert e X))
  have hninj : ¬ Function.Injective f := by
    intro hinj
    apply hd
    have heq : f ⟨(clusters g X U).part (g e).1, ((clusters g X U).part_mem).mpr h1U⟩ =
        f ⟨(clusters g X U).part (g e).2, ((clusters g X U).part_mem).mpr h2U⟩ := by
      apply Subtype.ext
      rw [hfv _ ((clusters g X U).mem_part h1U), hfv _ ((clusters g X U).mem_part h2U)]
      have hr : (paths g (insert e X) U).r (g e).1 (g e).2 := fun φ hφ =>
        hφ e (mem_inter.mpr ⟨mem_insert_self e X, he⟩)
      exact (((clusters g (insert e X) U).mem_part_iff_part_eq_part h2U h1U).mp
        (mem_part.mpr ⟨h1U, h2U, hr⟩)).symm
    exact congrArg Subtype.val (hinj heq)
  have hle : (clusters g (insert e X) U).parts.card ≤ (clusters g X U).parts.card := by
    simpa using Fintype.card_le_of_surjective f hsurj
  refine lt_of_le_of_ne hle fun hcard => hninj ?_
  exact ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsurj, by simpa using hcard.symm⟩).1

omit [Fintype V] in
theorem clusters_mono (h : X ⊆ D) :
    (clusters g D U).parts.card ≤ (clusters g X U).parts.card := by
  obtain ⟨f, hsurj, _⟩ := exists_surj_coarsen (clusters_le (g := g) (U := U) h)
  simpa using Fintype.card_le_of_surjective f hsurj

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.join_edge
#print axioms RailBridge.Uniform.clusters_mono
