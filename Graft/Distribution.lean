import Graft.Assembly
import Graft.Reserve
import Graft.Coloring

/-!
# Exact totals from two independent choices

The two sides do not need a common choice at the cut.
A crossing edge gets two uses from each side.
An internal edge gets two uses from each list on its side.
-/

namespace Graft.Layout
open Finset Spine
open scoped Classical
noncomputable section

variable {I E : Type} [LinearOrder I] [DecidableEq E] {D : Layout I E} {q : ℕ}

private theorem total_weight (X : Bool → Fin q → Finset E)
    (hx : ∀ s t, D.Pick s (X s t))
    (hu : ∀ s e, D.touches s e → ∃! t, e ∈ X s t)
    {P : Equiv.Perm E} (ha : D.Along P) (F J : Fin q → Bool → Finset E) (e : E) :
    (∑ t, ∑ r, D.weight (fun s => X s t) P (F t) (J t) r e) = 4 := by
  have hs (s : Bool) (d : E) : (∑ t, if d ∈ X s t then 2 else 0 : ℕ) =
      if D.touches s d then 2 else 0 := by
    by_cases h : D.touches s d
    · obtain ⟨t,ht,ht'⟩ := hu s d h
      rw [sum_eq_single_of_mem t (mem_univ _),if_pos ht,if_pos h]
      exact fun i _ hn => if_neg (fun h' => hn (ht' i h'))
    rw [if_neg h]
    exact sum_eq_zero fun i _ => if_neg (fun h' => h ((hx s i).valid d h'))
  have hi (s : Bool) : (∑ t, if P.symm e ∈ D.internalSet s (X s t) then 2 else 0 : ℕ) =
      if D.inside s e then 2 else 0 := by
    have he : D.inside s (P.symm e) ↔ D.inside s e := by
      have h1 := ha.first (P.symm e)
      have h2 := (ha.second (P.symm e)).1
      rw [Equiv.apply_symm_apply] at h1 h2
      simp only [inside,← h1,← h2]
    by_cases hin : D.inside s (P.symm e)
    · have ht : D.touches s (P.symm e) := .inl hin.1
      simpa [internalSet,hin,(he.mp hin),ht] using hs s (P.symm e)
    simp [internalSet,hin,← he]
  simp only [weight,Pi.add_apply,sum_add_distrib,use_sum,hi,hs]
  unfold touches inside
  cases D.side (D.a e).1 <;> cases D.side (D.b e).1 <;> simp

/-- Each copy on the grid has four uses in the full list. -/
theorem distribution [Fintype I] [Fintype E] (h : D.Counts q) :
    ∃ N : Fin q → Fin 3 → E → ℕ,
      (∀ e, ∑ t, ∑ r, N t r e = 4) ∧
      (∀ t r (f : I → Bool),
        (∀ e, 0 < N t r e → f (D.a e).1 = f (D.b e).1) → ∀ i j, f i = f j) ∧
      (∀ t r (f : I → ZMod 2), D.value (N t r) (onBlocks f) = 0) ∧
      (∀ t i, (∑ r, if D.value (N t r) (hit (i,true)) = 0 then 2 else 1 : ℕ) = 4) := by
  choose X hx hu using D.coloring h
  obtain ⟨P,hfix,hmove,hport⟩ := D.reserve h X hx hu
  have ha : D.Along P := ⟨hfix,hmove⟩
  have hs (t s) : D.Spare s (X s t) P := by
    intro i hi hl
    subst s
    exact hport i t hl
  choose F J hj using fun t s => repair (hx s t) (hx (!s) t) ha (hs t s)
  refine ⟨fun t => D.weight (fun s => X s t) P (F t) (J t),
    total_weight X hx hu ha F J,?_,?_,?_⟩
  · exact fun t => connected (X := fun s => X s t) (hj t)
  · exact fun t => all_blocks (X := fun s => X s t) (hj t)
  · exact fun t => visits (X := fun s => X s t) (hj t)

#print axioms distribution

end
end Graft.Layout
