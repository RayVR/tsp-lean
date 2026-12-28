import RemovableCycles.Pieces
import RemovableCycles.Smoothing

/-!
# Lift a cycle through the removed vertex

Replace each new edge by its two old edges. The result can meet the vertex twice.
Every circuit in the result leaves a connected complement.
-/

namespace RailBridge.RemovableCycles
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {v : V} {m : Finset E → ℝ} {A : Finset E} {e f : E}

variable {p : Fin 4 → E} {a : Fin 4 → Rest v} {B : Finset (Smaller g v)}

def expand (p : Fin 4 → E) (B : Finset (Smaller g v)) : Finset E :=
  univ.filter fun e => collapse g v p e ∈ B

@[simp] theorem mem_expand : e ∈ expand p B ↔ collapse g v p e ∈ B := by
  simp [expand]

theorem expand_even (h : Incidences g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hb : EvenState (smooth g a) B) : EvenState g (expand p B) := by
  intro F
  have ha (i) : F (g (p i)).1 + F (g (p i)).2 = F v + F (a i).val := by
    rcases h.ends i with hi|hi <;> simp [hi,add_comm]
  have hs (b : Bool) (i j : Fin 4) :
      (if Sum.inl b ∈ B then F v + F (a i).val else 0) +
      (if Sum.inl b ∈ B then F v + F (a j).val else 0) =
      if Sum.inl b ∈ B then F (a i).val + F (a j).val else 0 := by
    split_ifs
    · rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
    simp
  have hb' := hb fun u => F u.val
  rw [← univ_inter B, ← filter_mem_eq_inter] at hb'
  rw [expand,sum_filter,h.sum hl,Fin.sum_univ_four]
  simp only [h.at_arm,ha,collapse_keep,Fin.reduceEq,true_or,or_true,or_self,decide_true,decide_false]
  rw [add_assoc (_ + _) _ (if Sum.inl true ∈ B then F v + F (a 3).val else 0),
    hs false 0 1,hs true 2 3,add_comm (if Sum.inl false ∈ B then _ else _)]
  simpa only [sum_filter,Fintype.sum_sum_type,Fintype.sum_bool,smooth] using hb'

theorem outside_inj (h : Incidences g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (he : e ∉ star g v) (hne : e ≠ f) : collapse g v p e ≠ collapse g v p f := by
  intro heq
  rcases h.cases hl e with ⟨d,rfl⟩ | ⟨i,rfl⟩
  · rcases h.cases hl f with ⟨d',rfl⟩ | ⟨j,rfl⟩
    · simp only [collapse_keep,Sum.inr.injEq] at heq
      exact hne (congrArg Subtype.val heq)
    · simp only [collapse_keep,h.at_arm,reduceCtorEq] at heq
  exact he (h.image ▸ mem_image_of_mem p (mem_univ i))

variable [Fintype V]

theorem expand_connected (h : Incidences g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : Quartic g) (hc : Connected (smooth g a) Bᶜ)
    (ha : Circuit g A) (hs : A ⊆ expand p B) : Connected g Aᶜ := by
  intro F hF
  have arm (i : Fin 4) (he : p i ∉ A) : F v = F (a i).val := by
    have hh := hF (p i) (mem_compl.mpr he)
    rcases h.ends i with hi|hi <;> simpa [hi,eq_comm] using hh
  have rest : ∀ i j : Rest v, F i.val = F j.val := by
    apply hc (fun u => F u.val)
    rintro (b|d) hd
    · have ht (i : Fin 4) (hi : decide (i = 2 ∨ i = 3) = b) : F v = F (a i).val := by
        apply arm
        intro he
        have hu := mem_expand.mp (hs he)
        rw [h.at_arm,hi] at hu
        exact mem_compl.mp hd hu
      cases b
      · exact (ht 0 rfl).symm.trans (ht 1 rfl)
      exact (ht 2 rfl).symm.trans (ht 3 rfl)
    · refine hF d.val (mem_compl.mpr fun he => mem_compl.mp hd ?_)
      simpa only [mem_expand,collapse_keep] using hs he
  have hex : ∃ i, p i ∉ A := by
    by_contra! hn
    have hsub : star g v ⊆ A := by
      rw [← h.image]
      exact image_subset_iff.mpr fun i _ => hn i
    have hv : v ∈ vertices g A :=
      (vertex_iff hl).mpr ⟨p 0,mem_inter.mpr ⟨hn 0,h.image ▸ mem_image_of_mem p (mem_univ 0)⟩⟩
    have hz := ha.degree hl hv
    rw [inter_eq_right.mpr hsub,hg.degree] at hz
    contradiction
  obtain ⟨i,hi⟩ := hex
  have all (u : V) : F v = F u := by
    by_cases hu : u = v
    · rw [hu]
    exact (arm i hi).trans (rest _ ⟨u,hu⟩)
  exact fun u w => (all u).symm.trans (all w)

/-- If only the first new edge occurs, the split cannot separate its two arms. -/
theorem mate_mem (h : Incidences g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : Circuit g A) (hs : A ⊆ expand p B) (h0 : p 0 ∈ A)
    (hb : Sum.inl true ∉ B) : p 1 ∈ A := by
  by_contra h1
  have hv : v ∈ vertices g A :=
    (vertex_iff hl).mpr ⟨p 0,mem_inter.mpr ⟨h0,h.image ▸ mem_image_of_mem p (mem_univ 0)⟩⟩
  have hh : A ∩ star g v ⊆ {p 0} := by
    intro d hd
    obtain ⟨hd,hv⟩ := mem_inter.mp hd
    rw [← h.image] at hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    have hi := mem_expand.mp (hs hd)
    rw [h.at_arm] at hi
    fin_cases i
    · exact mem_singleton_self _
    · exact (h1 hd).elim
    · exact (hb hi).elim
    · exact (hb hi).elim
  have hn := card_le_card hh
  rw [card_singleton,ha.degree hl hv] at hn
  omega

end
end RailBridge.RemovableCycles
