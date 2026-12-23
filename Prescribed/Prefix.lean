import Prescribed.Partition
import PairLift

/-!
# A search with a prescribed initial path

At each step, first enter the component that contains the rest of the prescribed path.
A connected set that is still present stays in that component if it meets the path there.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {U A B : Finset V} {r s t x y : V}
    {J K L : Finset (SearchGroup V E)} {c : SearchGroup V E}

theorem SearchGroups.center_active (h : SearchGroups g r U L)
    (hc : c ∈ L) : c.center ∈ insert r U := by
  obtain ⟨he,hs⟩ := h.incident c hc
  obtain ⟨ha,hb⟩ := mem_inside.mp (h.sub hc he)
  have hx := hs he
  by_cases h₁ : (g c.link).1 = c.center
  · exact h₁ ▸ ha
  by_cases h₂ : (g c.link).2 = c.center
  · exact h₂ ▸ hb
  simp [star,h₁,h₂] at hx

private theorem path_in_component {l : List V} (hc : (x :: l).Chain' (Touch g))
    (hu : ∀ v ∈ x :: l, v ∈ U) (hx : x ∈ A)
    (ht : ∀ e ∈ inside g U, (g e).1 ∈ A ↔ (g e).2 ∈ A) :
    ∀ v ∈ x :: l, v ∈ A := by
  induction l generalizing x with
  | nil => simpa using hx
  | cons y l ih =>
    obtain ⟨⟨hne,e,he⟩,hc'⟩ := List.chain'_cons.mp hc
    have hx' := hu x (by simp)
    have hy' := hu y (by simp)
    have hy : y ∈ A := by
      rcases star_inter_ends hne he with ⟨ha,hb⟩|⟨ha,hb⟩
      · have h := ht e (by simp [ha,hb,hx',hy'])
        simpa only [ha,hb,hx,true_iff] using h
      have h := ht e (by simp [ha,hb,hx',hy'])
      simpa only [ha,hb,hx,iff_true] using h
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact hx
    exact ih hc' (fun v h => hu v (List.mem_cons_of_mem _ h)) hy v h

private theorem keep_component (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : r ∉ U) (hj : Joins g univ (insert r U)) (hs : A ⊆ U)
    (ht : ∀ e ∈ inside g U, (g e).1 ∈ A ↔ (g e).2 ∈ A)
    (ha : SearchGroups g r A J) :
    ∃ L, SearchGroups g r U L ∧ (A = U → L = J) ∧
      (∀ c ∈ L, c.center ∈ A → c ∈ J) := by
  by_cases h : A = U
  · exact ⟨J,h ▸ ha,fun _ => rfl,fun _ h _ => h⟩
  let B := U \ A
  have hu : A ∪ B = U := union_sdiff_of_subset hs
  have hb : B ⊆ U := sdiff_subset
  have he (e) (h : e ∈ inside g U) : (g e).1 ∈ B ↔ (g e).2 ∈ B := by
    simp only [B,mem_sdiff,(mem_inside.mp h).1,(mem_inside.mp h).2,ht e h]
  obtain ⟨K,hK⟩ := search_groups hl (fun h => hr (hb h)) (to_side hb he hj)
  have hd : Disjoint A B := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
  obtain ⟨hu',hd'⟩ := side_edges hl (by rwa [hu]) hd r
  refine ⟨J ∪ K,hu ▸ add_search_side hd hu' hd' ha hK,fun e => (h e).elim,?_⟩
  intro c hc hc'
  refine (mem_union.mp hc).resolve_right fun hk => ?_
  rcases mem_insert.mp (hK.center_active hk) with heq|hB
  · exact hr (heq ▸ hs hc')
  exact disjoint_left.mp hd hc' hB


/-- Preserve the search in each component that the initial path enters. -/
theorem search_along (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : r ∉ U) (hj : Joins g univ (insert r U)) {l : List V}
    (hn : (r :: l).Nodup) (hc : (r :: l).Chain' (Touch g)) (hs : ∀ v ∈ l, v ∈ U) :
    ∃ L, SearchGroups g r U L ∧
      (l ≠ [] → Joins g univ U → ∀ c ∈ L, c.center = r →
        c.edges = inside g (insert r U) \ inside g U) ∧
      ∀ (a : List V) t b, r :: l = a ++ t :: b →
        ∀ W, t ∈ W → W ⊆ insert r U → Joins g univ W → (∀ z ∈ a, z ∉ W) →
          ∃ T J, SearchGroups g t T J ∧ insert t T ⊆ insert r U ∧
            (∀ z ∈ a, z ∉ insert t T) ∧ (∀ c ∈ L, c.center ∈ W → c ∈ J) := by
  induction l generalizing r U with
  | nil =>
    obtain ⟨L,h⟩ := search_groups hl hr hj
    refine ⟨L,h,by simp,?_⟩
    rintro (_|⟨u,a⟩) t b he W _ _ _ _
    · have hr : r = t := (List.cons.inj he).1
      subst t
      exact ⟨U,L,h,Subset.refl _,by simp,fun _ h _ => h⟩
    simp at he
  | cons x l ih =>
    obtain ⟨⟨hrx,e,he⟩,hc'⟩ := List.chain'_cons.mp hc
    have heq : g e = (r,x) ∨ g e = (x,r) := by
      rcases star_inter_ends hrx he with ⟨h,h'⟩|⟨h,h'⟩
      · exact Or.inl (Prod.ext h h')
      exact Or.inr (Prod.ext h h')
    let A := (clusters g univ U).part x
    have hxU := hs x (by simp)
    have hx : x ∈ A := (clusters g univ U).mem_part hxU
    obtain ⟨_,ha,hj',hd⟩ := mem_clusters.mp ((clusters g univ U).part_mem.mpr hxU)
    change A ⊆ U at ha
    have ht (e) (he : e ∈ inside g U) : (g e).1 ∈ A ↔ (g e).2 ∈ A :=
      Classical.byContradiction fun h => disjoint_left.mp hd (mem_univ e)
        (mem_inter.mpr ⟨he,mem_border.mpr h⟩)
    have hn' := (List.nodup_cons.mp hn).2
    have hsub (v) (hv : v ∈ l) : v ∈ A.erase x :=
      mem_erase.mpr ⟨fun e => (List.nodup_cons.mp hn').1 (e ▸ hv),
        path_in_component hc' hs hx ht v (List.mem_cons_of_mem _ hv)⟩
    obtain ⟨K,hK,_,hp⟩ := ih (not_mem_erase x A) (by rwa [insert_erase hx]) hn' hc' hsub
    have hk := add_search_first hl (fun h => hr (ha h)) hx heq hK
    obtain ⟨L,hL,heL,hm⟩ := keep_component hl hr hj ha ht hk
    refine ⟨L,hL,?_,?_⟩
    · intro _ hU c hcl hce
      have hau : A = U := Subset.antisymm ha fun v hv =>
        mem_part.mpr ⟨hxU,hv,hU _ hxU _ hv⟩
      rw [heL hau] at hcl
      rcases mem_insert.mp hcl with rfl|hck
      · rw [← hau]
      have hh := hK.center_active hck
      rw [insert_erase hx,hce] at hh
      exact (hr (ha hh)).elim
    rintro (_|⟨u,a⟩) t b he W htW hW hw had
    · have hr : r = t := (List.cons.inj he).1
      subst t
      exact ⟨U,L,hL,Subset.refl _,by simp,fun _ h _ => h⟩
    obtain ⟨rfl,he'⟩ := List.cons.inj he
    have hrW : r ∉ W := had r (by simp)
    have hwU : W ⊆ U := fun v hv => (mem_insert.mp (hW hv)).resolve_left
      (fun h => hrW (h ▸ hv))
    have ha' (v) (hv : v ∈ t :: b) : v ∈ A := path_in_component hc' hs hx ht v
      (by rw [he']; exact List.mem_append_right _ hv)
    have hwA : W ⊆ A := by
      intro v hv
      have h := hw t htW v hv (fun v => decide (v ∈ A)) fun e he => by
        have hei := mem_inside.mp (mem_inter.mp he).2
        simp [ht e (mem_inside.mpr ⟨hwU hei.1,hwU hei.2⟩)]
      simpa [ha' t (by simp)] using h
    obtain ⟨T,J,hJ,hj₁,hj₂,hj₃⟩ := hp a t b he' W htW
      (by rwa [insert_erase hx]) hw (fun z hz => had z (List.mem_cons_of_mem _ hz))
    rw [insert_erase hx] at hj₁
    have hTU := hj₁.trans ha
    refine ⟨T,J,hJ,hTU.trans (subset_insert _ _),?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact fun h => hr (hTU h)
      exact hj₂ z hz
    intro c hc hw
    apply hj₃ c _ hw
    rcases mem_insert.mp (hm c hc (hwA hw)) with rfl|hk
    · exact (hrW hw).elim
    exact hk

#print axioms search_along

end
end RailBridge.Paired
