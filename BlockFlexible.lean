import MenuAngles
import MenuChoice

/-!
# The subdivided bipartite piece has a response for each mark

If the piece contains the two specified vertices, they are on opposite sides.
Select one side for the vertex where agreement requires one color.
Each vertex of the other side has two colors in each row.
-/
namespace Petersen.Blocks
open Finset RailBridge.Paired RailBridge.Branch

private theorem sides : ∀ s t, Near piece s t → ∃ w a : Fin 8,
    (∀ i, t = some i → i = w) ∧ (∀ i, s = some i → left i ≠ left w) ∧
    s ≠ some a ∧ t ≠ some a ∧ left a ≠ left w := by
  unfold Near
  decide +kernel

/-- Each choice of internal marks gives twelve rows. -/
theorem piece_flexible : Flexible piece (fun j v => .inl (j,v)) := by
  intro A D hm s t hst
  choose j hj using fun i => mark_choice i (hm i).1 (hm i).2.1 (hm i).2.2
  obtain ⟨w,a,ht,hs,hsa,hta,ha⟩ := sides s t hst
  let y := blockRows w (j w) (j (partner w)) (j (third w))
  have hc (m) := code_valid m (selectRow w (j w) (j (partner w)) (j (third w)) m)
  have he (m) (i) : internalEven (y m) i := (hc m).2.1 i
  obtain ⟨hcount,hlast,hboth⟩ := rows_good w (j w) (j (partner w)) (j (third w))
  have hb (i : Fin 8) (hi : left i ≠ left w) : Both piece y i := by
    intro m z
    obtain ⟨k,hk⟩ := hboth i hi m z
    rw [← (links_star i).1]
    exact ⟨_,mem_image_of_mem _ (mem_univ k),hk⟩
  refine ⟨a,y,fun m => (hc m).1,?_,fun m => (hc m).2.2.paths,
    fun i hi => hb i (hs i hi),⟨hsa,hta,hb a ha⟩,?_,?_,?_⟩
  · intro m i
    rw [← (links_star i).1,sum_image (links_star i).2.injOn]
    exact he m i
  · intro i
    rw [mark_count (fun m => he m i) (hj i)]
    exact (hcount i (j i)).2 ⟨fun h => congrArg j h,fun h => congrArg j h,fun h => congrArg j h⟩
  · intro i e he' f hf'
    by_cases hef : e = f
    · simp [differences,hef]
    obtain ⟨q,hq⟩ := mark_choice i he' hf' hef
    rw [mark_count (fun m => he m i) hq]
    exact (hcount i q).1
  · intro i hi m hpair e hmem
    have hiw := ht i hi
    subst i
    have heq := hlast m ((hj w _ (he m w)).mp hpair)
    have hconst (u : Link) (hu : u ∈ star piece (.inr w)) :
        y m u = y m (links w 0) := by
      rw [← (links_star w).1] at hu
      obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      exact heq k
    exact (hconst e hmem).trans (hconst _ (hm w).1).symm

#print axioms piece_flexible
end Petersen.Blocks
