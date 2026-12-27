import TripleLines.Series
import LayerExpansion

/-!
# Two insertions preserve simplicity, bipartiteness and expansion
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

section

variable {V W E F I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype I]
    {g : E ⊕ I → V × V} {p : Fin 3 → E ⊕ I → Bool}
    {h : F → W × W} {a : I → W × W} {r : Fin 3 → F → Bool} {s : Fin 3 → I → Bool}

open Branch Layers

omit [Fintype W] in
theorem changes_bool (h : F → W × W) (f : W → Bool) : (changes h f).card = boundary h f := by
  simp [changes,card_filter,boundary,jump]

omit [Fintype V] in
theorem Passage.boundary_le (hs : Passage h a s r) (g : E ⊕ I → V × V) (f : V ⊕ W → Bool) :
    boundary g (f ∘ Sum.inl) ≤ boundary (extend g h a) f := by
  simpa only [changes_bool] using hs.changes g f

omit [Fintype V] in
theorem insertion_le (g : E ⊕ Fin 3 → V × V) (f : V ⊕ Hub → Bool) :
    boundary g (f ∘ Sum.inl) ≤ boundary (extend g corners across) f := by
  have hf (_ : Fin 3) : PathSubtour.Nonconstant shortPin := ⟨0,1,by decide⟩
  obtain ⟨r,hr⟩ := path_passage (s := fun _ => shortPin) hf
  exact hr.boundary_le g f

omit [Fintype V] in
theorem series_le (g : E ⊕ Fin 3 → V × V) (f : (V ⊕ Hub) ⊕ Hub → Bool) :
    boundary g ((f ∘ Sum.inl) ∘ Sum.inl) ≤ boundary (series g) f := by
  apply (insertion_le g (f ∘ Sum.inl)).trans
  have h := insertion_le (second g) f
  refine le_trans (le_of_eq ?_) h
  exact (Equiv.sum_comp (again E) (fun e =>
    jump (f (.inl (extend g corners across e).1)) (f (.inl (extend g corners across e).2)))).symm

/-- The twelve new cities cost at most three units in the expansion parameter.
The bound has no dependence on the initial order. -/
theorem series_expands {g : E ⊕ Fin 3 → V × V} {K : ℕ}
    (hx : Expands g K)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (series g) f) :
    Expands (series g) (K+3) := by
  intro f
  by_cases hf : PathSubtour.Nonconstant f
  · obtain ⟨b,hb⟩ := hx ((f ∘ Sum.inl) ∘ Sum.inl)
    have he := hb.trans (Nat.mul_le_mul_left _ (series_le g f))
    have h (q : Hub → Bool) : (∑ v, jump (q v) b) ≤ 6 := by
      refine (sum_le_sum (s := univ) (g := fun _ => 1) (fun v _ => ?_)).trans ?_
      · unfold jump
        split <;> simp
      simp [Hub]
    have ha := h (fun v => f (.inl (.inr v)))
    have hd := h (fun v => f (.inr v))
    refine ⟨b,?_⟩
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,add_mul]
    simp only [Function.comp_apply] at he
    have := hc f hf
    omega
  let b := f (.inr (false,0))
  have hu (x) : f x = b := Classical.byContradiction fun hne =>
    hf ⟨x,.inr (false,0),hne⟩
  exact ⟨b,by simp [jump,hu]⟩

#print axioms series_expands

end

/-! ## Simple bipartite graphs after insertion -/

section

open Branch

variable {V E : Type} {g : E ⊕ Fin 3 → V × V}

theorem insert_simple (hi : Function.Injective (fun e => s((g e).1,(g e).2))) :
    Function.Injective (fun e => s((extend g corners across e).1,(extend g corners across e).2)) := by
  rintro (e|⟨i,b⟩|⟨i,j⟩) (d|⟨k,c⟩|⟨k,m⟩) h
  · have he : Sum.inl e = (Sum.inl d : E ⊕ Fin 3) :=
      hi (Sym2.eq_iff.mpr (by simpa [Sym2.eq_iff,extend] using h))
    exact congrArg Sum.inl (Sum.inl.inj he)
  all_goals simp [Sym2.eq_iff,extend,corners,side,across] at h ⊢
  · rcases h with ⟨_,h⟩
    cases b <;> cases c <;> simp_all
  exact h

theorem series_simple (hi : Function.Injective (fun e => s((g e).1,(g e).2))) :
    Function.Injective (fun e => s((series g e).1,(series g e).2)) :=
  insert_simple (g := second g) ((insert_simple hi).comp (again E).injective)

def shade (f : V → Bool) : V ⊕ Hub → Bool
  | .inl v => f v
  | .inr x => !x.1

theorem insert_bipartite (z : V → Bool) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hp : ∀ i, z (g (.inr i)).1 = false) :
    ∀ e, shade z (extend g corners across e).1 ≠ shade z (extend g corners across e).2 := by
  rintro (e|⟨i,_|_⟩|⟨i,j⟩)
  · exact hz _
  · simp [extend,across,side,hp,shade]
  · have h := hz (.inr i)
    simp [hp] at h
    simp [extend,across,side,h,shade]
  · simp [extend,corners,shade]

theorem series_bipartite (z : V → Bool) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hp : ∀ i, z (g (.inr i)).1 = false) :
    ∃ x : (V ⊕ Hub) ⊕ Hub → Bool, ∀ e, x (series g e).1 ≠ x (series g e).2 :=
  ⟨shade (shade z),insert_bipartite (g := second g) (shade z)
    (fun e => insert_bipartite z hz hp (again E e)) hp⟩

#print axioms series_simple
#print axioms series_bipartite

end

end
end RailBridge.PairRank
