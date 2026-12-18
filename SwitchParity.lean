import CapPatterns

/-!
# Parity at a switched rail

The two cycles have the same boundary on rail labels.
On each rail the two endpoint parities agree.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def terminal (f g : I → ZMod 2) (b : Bool) (i : I) : ZMod 2 :=
  if b then g i else f i

def sideSum (A : Equiv.Perm I) (p q : I → Bool) (P : Finset I)
    (f g : I → ZMod 2) : ZMod 2 :=
  ∑ i ∈ P, (terminal f g (p i) i + terminal f g (q (A i)) (A i))

private def sideCoeff (A : Equiv.Perm I) (p q : I → Bool)
    (P : Finset I) (i : I) : Bool :=
  (decide (i ∈ P) && p i) ^^ (decide (A.symm i ∈ P) && q i)

private theorem zadd_self (a : ZMod 2) : a + a = 0 := by
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  calc
    a + a = 2 * a := by ring
    _ = 0 := by rw [htwo, zero_mul]

omit [Fintype I] [DecidableEq I] in
private theorem terminal_eq (f g : I → ZMod 2) (b : Bool) (i : I) :
    terminal f g b i = f i + if b then f i + g i else 0 := by
  cases b <;> simp [terminal]
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  calc
    g i = 0 + g i := by simp
    _ = (2 : ZMod 2) * f i + g i := by rw [htwo, zero_mul]
    _ = f i + (f i + g i) := by ring

private theorem sum_perm_filter (A : Equiv.Perm I) (P : Finset I)
    (h : I → ZMod 2) :
    (∑ i ∈ P, h (A i)) = ∑ j, if A.symm j ∈ P then h j else 0 := by
  calc
    (∑ i ∈ P, h (A i)) = ∑ i, if i ∈ P then h (A i) else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ j, if A.symm j ∈ P then h j else 0 := by
      simpa using Equiv.sum_comp A (fun j => if A.symm j ∈ P then h j else 0)

private theorem sideSum_decompose (A : Equiv.Perm I) (p q : I → Bool)
    (P : Finset I) (f g : I → ZMod 2) :
    sideSum A p q P f g = (∑ i ∈ P, (f i + f (A i))) +
      ∑ i, if sideCoeff A p q P i then f i + g i else 0 := by
  have hout : (∑ i ∈ P, if p i then f i + g i else 0) =
      ∑ i, if decide (i ∈ P) && p i then f i + g i else 0 := by
    calc
      (∑ i ∈ P, if p i then f i + g i else 0) =
          ∑ i ∈ P, if decide (i ∈ P) && p i then f i + g i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        cases hp : p i <;> simp [hi, hp]
      _ = ∑ i, if decide (i ∈ P) && p i then f i + g i else 0 := by
        apply Finset.sum_subset (Finset.subset_univ P)
        intro i _ hi
        simp [hi]
  have hin : (∑ i ∈ P, if q (A i) then f (A i) + g (A i) else 0) =
      ∑ i, if decide (A.symm i ∈ P) && q i then f i + g i else 0 := by
    calc
      (∑ i ∈ P, if q (A i) then f (A i) + g (A i) else 0) =
          ∑ i, if A.symm i ∈ P then (if q i then f i + g i else 0) else 0 :=
        sum_perm_filter A P (fun i => if q i then f i + g i else 0)
      _ = ∑ i, if decide (A.symm i ∈ P) && q i then f i + g i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : A.symm i ∈ P <;> cases hq : q i <;> simp [hi, hq]
  have hpoint (i : I) :
      (terminal f g (p i) i + terminal f g (q (A i)) (A i)) =
        (f i + f (A i)) +
          ((if p i then f i + g i else 0) +
            if q (A i) then f (A i) + g (A i) else 0) := by
    rw [terminal_eq, terminal_eq]
    ring
  unfold sideSum
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [hout, hin, ← Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib]
  apply congrArg (∑ i ∈ P, (f i + f (A i)) + ·)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hiP : i ∈ P <;> by_cases hAiP : A.symm i ∈ P <;>
    cases hp : p i <;> cases hq : q i <;>
    simp [sideCoeff, hiP, hAiP, hp, hq, zadd_self]

theorem sideSum_all (A : Equiv.Perm I) (p q : I → Bool) (W : Finset I)
    (h : ∀ i, i ∈ W ↔ p i ≠ q i) (f g : I → ZMod 2) :
    sideSum A p q Finset.univ f g = ∑ i ∈ W, (f i + g i) := by
  rw [sideSum_decompose]
  have hbase : (∑ i, (f i + f (A i))) = 0 := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp A f]
    have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [← two_mul, htwo, zero_mul]
  rw [hbase, zero_add]
  calc
    (∑ i, if sideCoeff A p q Finset.univ i then f i + g i else 0) =
        ∑ i, if i ∈ W then f i + g i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := h i
      cases hp : p i <;> cases hq : q i <;>
        simp [sideCoeff, hp, hq] at hi ⊢ <;> simp [hi]
    _ = ∑ i ∈ W, (f i + g i) := by
      rw [← Finset.sum_filter]
      simp

private theorem boundary_mem (A : Equiv.Perm I) (P T : Finset I)
    (hP : ∀ f : I → ZMod 2,
      (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i)
    {i : I} (hi : i ∈ T) :
    (decide (i ∈ P) ^^ decide (A.symm i ∈ P)) = true := by
  let d : I → ZMod 2 := fun j => if j = i then 1 else 0
  have hb := hP d
  rw [Finset.sum_add_distrib] at hb
  have hout : (∑ j ∈ P, d j) = if i ∈ P then 1 else 0 := by
    simp [d]
  have hin : (∑ j ∈ P, d (A j)) = if A.symm i ∈ P then 1 else 0 := by
    rw [sum_perm_filter A P d]
    rw [Finset.sum_eq_single i]
    · simp [d]
    · intro j _ hji
      simp [d, hji]
    · simp
  have hright : (∑ j ∈ T, d j) = 1 := by simp [d, hi]
  rw [hout, hin, hright] at hb
  by_cases hiP : i ∈ P <;> by_cases hAiP : A.symm i ∈ P <;>
    simp [hiP, hAiP] at hb ⊢

theorem switch_parity (A B : Equiv.Perm I) (p q u v : I → Bool)
    (W T P Q : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i)
    (hT : Wᶜ ⊆ T)
    (hP : ∀ f : I → ZMod 2,
      (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i)
    (hQ : ∀ f : I → ZMod 2,
      (∑ i ∈ Q, (f i + f (B i))) = ∑ i ∈ T, f i) :
    ∃ U : Finset I, Wᶜ ⊆ U ∧ ∀ f g : I → ZMod 2,
      sideSum A p q P f g + sideSum B u v Q f g =
        ∑ i ∈ U, (f i + g i) := by
  have hsw' := hsw
  clear hsw'
  let U : Finset I := Finset.univ.filter fun i =>
    sideCoeff A p q P i ^^ sideCoeff B u v Q i
  have hsub : Wᶜ ⊆ U := by
    intro i hi
    have hiW : i ∉ W := by simpa using hi
    have hiT : i ∈ T := hT hi
    obtain ⟨hpq, huv, hpu⟩ := hstraight i hiW
    have hPA := boundary_mem A P T hP hiT
    have hQB := boundary_mem B Q T hQ hiT
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold sideCoeff
    rw [← hpq, ← huv]
    by_cases hiP : i ∈ P <;> by_cases hAiP : A.symm i ∈ P <;>
      by_cases hiQ : i ∈ Q <;> by_cases hBiQ : B.symm i ∈ Q <;>
      cases hp : p i <;> cases hu : u i <;>
      simp [hiP, hAiP, hiQ, hBiQ, hp, hu] at hPA hQB hpu ⊢
  refine ⟨U, hsub, ?_⟩
  intro f g
  rw [sideSum_decompose, sideSum_decompose, hP f, hQ f]
  have hbase : (∑ i ∈ T, f i) + ∑ i ∈ T, f i = 0 := zadd_self _
  calc
    ((∑ i ∈ T, f i) + ∑ i, if sideCoeff A p q P i then f i + g i else 0) +
        ((∑ i ∈ T, f i) + ∑ i, if sideCoeff B u v Q i then f i + g i else 0) =
        ((∑ i ∈ T, f i) + ∑ i ∈ T, f i) +
          ((∑ i, if sideCoeff A p q P i then f i + g i else 0) +
            ∑ i, if sideCoeff B u v Q i then f i + g i else 0) := by ring
    _ = (∑ i, if sideCoeff A p q P i then f i + g i else 0) +
        ∑ i, if sideCoeff B u v Q i then f i + g i else 0 := by rw [hbase, zero_add]
    _ = ∑ i, ((if sideCoeff A p q P i then f i + g i else 0) +
        (if sideCoeff B u v Q i then f i + g i else 0)) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ i, if sideCoeff A p q P i ^^ sideCoeff B u v Q i
          then f i + g i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      cases hA : sideCoeff A p q P i <;> cases hB : sideCoeff B u v Q i <;>
        simp [hA, hB, zadd_self]
    _ = ∑ i ∈ U, (f i + g i) := by
      rw [← Finset.sum_filter]

#print axioms RailBridge.sideSum_all
#print axioms RailBridge.switch_parity

end

end RailBridge
