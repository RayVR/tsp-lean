import Spine.Parity

/-!
# The three external rows
-/

namespace Spine
open Finset RailBridge TightChain
noncomputable section

variable {I : Type} [Fintype I] [LinearOrder I]

def mainUse (J : Finset I) (r : Fin 3) (j : I) : ℕ :=
  if r = 0 then 1 else if r = 1 then (if j ∈ J then 1 else 0) else (if j ∈ J then 0 else 1)

/-- One copy on each of the last two rows for the parity correction.
At each other position except k, put a double in the row that lacks the first edge. -/
def extraUse (F J : Finset I) (k : I) (r : Fin 3) (j : I) : ℕ :=
  if r = 0 then 0 else if j ∈ F then 1 else if j = k then 0
  else if j ∈ J then (if r = 1 then 0 else 2) else (if r = 1 then 2 else 0)

def output (Q P : I → Contact I) (U W : I → ℕ) (f : I × Bool → ZMod 2) : ZMod 2 :=
  (∑ j, (U j : ZMod 2) * ends (Q j) f) + ∑ j, (W j : ZMod 2) * ends (P j) f

/-- The part of a certificate that depends only on the external contacts. -/
structure Rows (Q P : I → Contact I) (U W : Fin 3 → I → ℕ) (k : I) : Prop where
  main : ∀ j, ∑ r, U r j = 2
  extra : ∀ j, ∑ r, W r j = if j = k then 0 else 2
  supply : ∀ r j, j ≠ k → 0 < U r j + W r j
  parity : ∀ r f, output Q P (U r) (W r) (onBlocks f) = 0
  visits : ∀ i, (∑ r, if output Q P (U r) (W r) (hit (i,true)) = 0 then 2 else 1 : ℕ) = 4

omit [Fintype I] in
theorem count_main (J : Finset I) (j : I) : ∑ r, mainUse J r j = 2 := by
  rw [Fin.sum_univ_three]
  by_cases h : j ∈ J <;> simp [mainUse,h]

omit [Fintype I] in
theorem count_extra (F J : Finset I) (k : I) (hk : k ∉ F) (j : I) :
    ∑ r, extraUse F J k r j = if j = k then 0 else 2 := by
  by_cases hj : j = k
  · subst j
    simp [Fin.sum_univ_succ,extraUse,hk]
  by_cases g : j ∈ F <;> by_cases h : j ∈ J <;> simp [Fin.sum_univ_succ,extraUse,g,h,hj]

omit [Fintype I] in
theorem count_supply (F J : Finset I) (k : I) (r : Fin 3) (j : I) (hj : j ≠ k) :
    0 < mainUse J r j + extraUse F J k r j := by
  fin_cases r <;> simp [mainUse,extraUse,hj] <;> split_ifs <;> decide

omit [LinearOrder I] in
theorem output_add (Q P : I → Contact I) (U W : I → ℕ) (f g : I × Bool → ZMod 2) :
    output Q P U W (f+g) = output Q P U W f + output Q P U W g := by
  have h (z : Contact I) : ends z (f+g) = ends z f + ends z g := by
    simp only [ends,Pi.add_apply]
    abel
  simp only [output,h,mul_add,sum_add_distrib]
  abel

theorem formula (Q P : I → Contact I) (F J : Finset I) (k : I)
    (f : I × Bool → ZMod 2) (r : Fin 3) :
    output Q P (mainUse J r) (extraUse F J k r) f =
      if r = 0 then total Q univ f
      else (if r = 1 then total Q J f else total Q Jᶜ f) + total P F f := by
  have hz : (2 : ZMod 2) = 0 := by decide
  have hu (s : Finset I) : total Q s f = ∑ j, if j ∈ s then ends (Q j) f else 0 := by
    simp [total, ← sum_filter]
  have hp : total P F f = ∑ j, if j ∈ F then ends (P j) f else 0 := by
    simp [total, ← sum_filter]
  fin_cases r
  · simp [output,mainUse,extraUse,total]
  all_goals
    simp [output,mainUse,extraUse,hu,hp,hz]

private lemma two_rows : ∀ a b c : ZMod 2, a + b + c = 0 → a = 1 ∨ b = 1 →
    ((if a = 0 then 2 else 1) + ((if b = 0 then 2 else 1) + ((if c = 0 then 2 else 1))) : ℕ)
      = 4 := by decide

private lemma bool_sum : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide

theorem row_sum (Q P : I → Contact I) (F J : Finset I) (k : I) (f : I × Bool → ZMod 2) :
    let n := fun r => output Q P (mainUse J r) (extraUse F J k r) f
    n 0 + n 1 + n 2 = 0 := by
  dsimp
  have h : total Q J f + total Q Jᶜ f = total Q univ f := sum_add_sum_compl _ _
  simp only [formula]
  norm_num
  rw [← h]
  exact (show ∀ a b c : ZMod 2, a+b+(a+c)+(b+c)=0 by decide) _ _ _

theorem row_parity {Q P : I → Contact I} {F J : Finset I} (k : I)
    (h0 : ∀ f, total Q univ (onBlocks f) = 0)
    (h1 : ∀ f, total Q J (onBlocks f) = total P F (onBlocks f)) :
    ∀ r f, output Q P (mainUse J r) (extraUse F J k r) (onBlocks f) = 0 := by
  intro r f
  have z : output Q P (mainUse J 0) (extraUse F J k 0) (onBlocks f) = 0 := by
    simp [formula,h0]
  have o : output Q P (mainUse J 1) (extraUse F J k 1) (onBlocks f) = 0 := by
    simpa [formula,bool_sum] using h1 f
  fin_cases r
  · exact z
  · exact o
  · simpa [z,o] using row_sum Q P F J k (onBlocks f)

theorem four_visits (Q P : I → Contact I) (F J : Finset I) (k : I) (i : I)
    (h : ∀ r f, output Q P (mainUse J r) (extraUse F J k r) (onBlocks f) = 0)
    (hw : ∃ b, total Q univ (hit (i,b)) = 1 ∨
        (∀ j, ends (Q j) (hit (i,b)) = 0) ∧ total P F (hit (i,b)) = 1) :
    (∑ r, if output Q P (mainUse J r) (extraUse F J k r) (hit (i,true)) = 0 then 2 else 1 : ℕ) = 4 := by
  obtain ⟨b,hb⟩ := hw
  have he (r) : output Q P (mainUse J r) (extraUse F J k r) (hit (i,true)) =
      output Q P (mainUse J r) (extraUse F J k r) (hit (i,b)) := by
    cases b
    · symm
      rw [← bool_sum,← output_add,hit_split,h]
    · rfl
  simp only [he]
  rw [Fin.sum_univ_three,add_assoc]
  refine two_rows _ _ _ (row_sum Q P F J k (hit (i,b))) ?_
  rcases hb with hq|⟨hq,hp⟩
  · left
    simp [formula,hq]
  · right
    have hz : total Q J (hit (i,b)) = 0 := sum_eq_zero fun j _ => hq j
    simp [formula,hz,hp]

variable [OrderBot I] [OrderTop I] [Nontrivial I]

/-- The parity correction can omit the double at one of the two first positions. -/
theorem three_rows {Q P : I → Contact I} (σ : Equiv.Perm I)
    (hq : ∀ j, (Q j).1.1 < (Q j).2.1) (hp : ∀ j, (P j).1.1 < (P j).2.1)
    (hs : ∀ j, (Q j).1.1 = src j) (ht : ∀ j, (Q j).2.1 = dst (σ j))
    (hu : ∀ j, (P j).1.1 = src j)
    (hl : ∀ j, dst (σ j) = ⊤ → (Q j).2.2 = decide (σ j = ⊤))
    (hf : ∀ j, src j = ⊥ → (P j).1.2 = decide (j = ⊤))
    (hc : ∀ i, i ≠ ⊥ → i ≠ ⊤ → (P i).1.2 = !(Q (σ.symm i)).2.2) :
    ∃ U W k, Rows Q P U W k ∧ ∀ i, i ≠ ⊤ → ∃ j, j ≠ k ∧ src j = i := by
  obtain ⟨k,hk,hv⟩ := spare_position σ hs ht hu hl hf hc
  let S := (univ.erase k).image (fun j => (P j).1)
  have mem (p) : p ∈ S ↔ ∃ j, j ≠ k ∧ (P j).1 = p := by simp [S]
  obtain ⟨F,hsub,hcount⟩ := correct_ports P (univ.erase k) (fun _ => 1) S hp
    (fun _ hp => mem_image.mp hp)
  have hF : k ∉ F := fun h => (mem_erase.mp (hsub h)).1 rfl
  obtain ⟨J,hJ⟩ := correct_blocks Q P F hq (by
    intro i hi
    obtain ⟨j,_,hj⟩ := hk i hi
    exact ⟨j,(hs j).trans hj⟩)
  have h := row_parity k (assignment_even Q σ hs ht) hJ
  refine ⟨mainUse J,extraUse F J k,k,⟨count_main J,count_extra F J k hF,
    count_supply F J k,h,?_⟩,hk⟩
  intro i
  obtain ⟨b,hb⟩ := hv i
  exact four_visits Q P F J k i h ⟨b,hb.imp_right fun h => ⟨h.1,hcount _ ((mem _).mpr h.2)⟩⟩

#print axioms three_rows

end
end Spine
