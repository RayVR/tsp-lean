import OpenPaths

/-!
# Six patterns from one pair and one even set

At a vertex, the second set needs one point in common with
the pair to give all six pairs. If the intersection is even,
the pair must have one of the two permitted divisions.
-/

namespace CutParityLaw.PathPair

open Finset
noncomputable section
local notation "𝔽" => ZMod 2

def bit (b : Bool) : 𝔽 := if b then 1 else 0

theorem even_pattern (f : Fin 4 → Bool) (h : (∑ j, bit (f j)) = 0) :
    ∃ p : Pattern, parity p = f := by
  have he : ∀ a b c d : Bool, bit a + bit b + bit c + bit d = 0 →
      ∃ p : Pattern, parity p 0 = a ∧ parity p 1 = b ∧ parity p 2 = c ∧ parity p 3 = d := by
    decide
  rw [Fin.sum_univ_four] at h
  obtain ⟨p,ha,hb,hc,hd⟩ := he _ _ _ _ h
  exact ⟨p,funext (by intro j; fin_cases j <;> assumption)⟩

theorem pair_pattern (f : Fin 4 → Bool) (h : (∑ j, bit (f j)) = 0)
    (h₁ : ∃ j, f j = true) (h₀ : ∃ j, f j = false) :
    ∃ p : Pattern, p.1 < 3 ∧ parity p = f := by
  obtain ⟨p,rfl⟩ := even_pattern f h
  exact ⟨p,(show ∀ q : Pattern, (∃ j, parity q j = true) → (∃ j, parity q j = false) →
    q.1 < 3 by decide) p h₁ h₀,rfl⟩

def turn (p : Pattern) (f : Fin 4 → Bool) : 𝔽 :=
  ∑ j, if parity p j then bit (f j) else 0

def output (p : Pattern) (t : 𝔽) : Fin 3 :=
  if t = 1 then 0 else if p.1 = 1 then 1 else 2

private def swapRows (b : Bool) (x : Fin 3 × Bool) : Fin 3 × Bool :=
  if x.1 = 0 then x else (if x.1 = 1 then 2 else 1, x.2 ^^ b)

private theorem swap_bit (p q : Pattern) (hp : p.1 < 3) (hq : q.1 = 3)
    (x : Fin 3 × Bool) (j : Fin 4) :
    parity (combine p p (swapRows q.2 x)) j = combineBit (parity p j) (parity q j) x := by
  rw [parity_combine _ _ hp hp]
  have he : parity q j = q.2 := by simp [parity,stateBit,baseBit,hq]
  rw [he]
  exact (show ∀ a b x, combineBit a a (swapRows b x) = combineBit a b x by decide) _ _ _

/-- One pair and an even set give the required corner whenever
the pair is permitted or the intersection is odd. -/
theorem six_patterns (p : Pattern) (hp : p.1 < 3) (f : Fin 4 → Bool)
    (he : (∑ j, bit (f j)) = 0) (ht : turn p f ≠ 1 → p.1 ≠ 2) :
    ∃ w : Fin 3 × Bool → Pattern,
      Projects (fun _ => 1/6) w (corner (output p (turn p f))) ∧
      ∀ x j, parity (w x) j = combineBit (parity p j) (f j) x := by
  obtain ⟨q,rfl⟩ := even_pattern f he
  have hv : turn p (parity q) = if q.1 < 3 ∧ p.1 ≠ q.1 then 1 else 0 := by
    unfold turn
    rw [Fin.sum_univ_four]
    clear ht
    decide +revert
  rw [hv] at ht ⊢
  by_cases hq : q.1 < 3
  · have hne (h : p.1 = q.1) : p.1 ≠ 2 := ht (by simp [h])
    refine ⟨combine p q,?_,parity_combine p q hp hq⟩
    simpa [combineCorner,output,hq] using combine_projects p q hp hq hne
  have h₃ : q.1 = 3 := by omega
  have hn : p.1 ≠ 2 := ht (by simp [hq])
  have hi := (show ∀ b x, swapRows b (swapRows b x) = x by decide) q.2
  let σ : Equiv.Perm (Fin 3 × Bool) := ⟨swapRows q.2,swapRows q.2,hi,hi⟩
  refine ⟨fun x => combine p p (swapRows q.2 x),?_,swap_bit p q hp h₃⟩
  intro s b
  refine (Equiv.sum_comp σ (fun x => if combine p p x = (s,b) then (1/6:ℝ) else 0)).trans ?_
  simpa [combineCorner,output,hq] using combine_projects p p hp hp (fun _ => hn) s b

#print axioms six_patterns

end
end CutParityLaw.PathPair
