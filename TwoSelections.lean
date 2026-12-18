import TwoExits

/-!
# Two complementary choices of outgoing arcs

Each choice gives a connected graph. The proof extends a tree towards
a fixed root. It keeps an exit for the second choice on each nonempty
set that does not contain the root.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (a : V × Bool → V)

/-- Each vertex uses one outgoing arc of each color. -/
theorem two_selections [Nonempty V] (h2 : TwoExits a) :
    ∃ s : V → Bool, Connected (fun u => (u, a (u,s u))) univ ∧
      Connected (fun u => (u, a (u,!s u))) univ := by
  classical
  let r := Classical.choice (inferInstance : Nonempty V)
  let valid := fun (R : Finset V) (s : V → Bool) =>
    r ∈ R ∧
    (∀ f : V → Bool, (∀ u ∈ R, f u = f (a (u,s u))) → ∀ u ∈ R, f u = f r) ∧
    (∀ S : Finset V, S.Nonempty → r ∉ S →
      ∃ e : V × Bool, e.1 ∈ S ∧ a e ∉ S ∧ (e.1 ∉ R ∨ e.2 ≠ s e.1))
  let sets := univ.filter fun R => ∃ s, valid R s
  have hne : sets.Nonempty := by
    refine ⟨{r},mem_filter.mpr ⟨mem_univ _, fun _ => false, mem_singleton_self _, ?_, ?_⟩⟩
    · intro f _ u hu
      rw [mem_singleton.mp hu]
    · intro S hs hr
      have hpr : S ≠ univ := fun h => hr (h.symm ▸ mem_univ r)
      obtain ⟨e,he,ha,_⟩ := h2 S hs hpr (r,true)
      exact ⟨e,he,ha,Or.inl (fun h => hr (mem_singleton.mp h ▸ he))⟩
  obtain ⟨R,hR,hmax⟩ := exists_max_image sets card hne
  obtain ⟨s,hr,ha,hb⟩ := (mem_filter.mp hR).2
  have hall : R = univ := by
    by_contra hproper
    obtain ⟨e,he,he',hu⟩ := reserve_exit a (free := fun e => e.1 ∉ R ∨ e.2 ≠ s e.1)
      hr h2 (fun _ h => Or.inl h) hb hproper
    let t := fun u => if u = e.1 then e.2 else s u
    have hvalid : valid (insert e.1 R) t := by
      refine ⟨mem_insert_of_mem hr, ?_, ?_⟩
      · intro f hf
        have old : ∀ u ∈ R, f u = f r := by
          apply ha
          intro u h
          have hne : u ≠ e.1 := fun heq => he (heq ▸ h)
          simpa [t, hne] using hf u (mem_insert_of_mem h)
        intro u h
        rcases mem_insert.mp h with h|h
        · subst u
          have heq : f e.1 = f (a e) := by
            simpa [t] using hf e.1 (mem_insert_self _ _)
          exact heq.trans (old _ he')
        · exact old _ h
      · intro S hs hr'
        obtain ⟨f,hf,hf',hfree,hne⟩ := hu S hs hr'
        refine ⟨f,hf,hf',?_⟩
        by_cases h : f.1 = e.1
        · right
          simp only [t, if_pos h]
          exact fun h' => hne (Prod.ext h h')
        · simpa [t,h] using hfree
    have hle := hmax _ (mem_filter.mpr ⟨mem_univ _, t, hvalid⟩)
    rw [card_insert_of_not_mem he] at hle
    omega
  subst R
  refine ⟨s,?_,?_⟩
  · intro f hf u v
    exact (ha f hf u (mem_univ _)).trans (ha f hf v (mem_univ _)).symm
  · intro f hf u v
    have h (w : V) : f w = f r := by
      refine Classical.byContradiction fun he => ?_
      let S := univ.filter fun x => f x ≠ f r
      obtain ⟨⟨x,i⟩,hx,hx',hfree⟩ := hb S ⟨w, mem_filter.mpr ⟨mem_univ _,he⟩⟩ (by simp [S])
      have hne : i ≠ s x := hfree.resolve_left (not_not.mpr (mem_univ x))
      have hh : ∀ a b : Bool, a ≠ b → a = !b := by decide
      apply hx'
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change f (a (x,i)) ≠ f r
      rw [hh _ _ hne, ← hf x (mem_univ _)]
      exact (mem_filter.mp hx).2
    exact (h u).trans (h v).symm

#print axioms two_selections

end
end RailBridge
