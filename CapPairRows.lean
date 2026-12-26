import CapPairParity

/-!
# Lift the connected rows from two words to all paths

On each of the two words, keep the original choice or its complement.
The triangles keep their original sides. A doubled connector does not
affect the parity at any port.
-/

namespace RailBridge.CapWord

open Finset Subdivision.LineCore Paired
noncomputable section

variable {E I J A L : Type} [Fintype E] [DecidableEq E] [Fintype I] [Fintype J]
    {R : Equiv.Perm (E × Bool)} {U : Word I (E × Bool)} {W : Word J (E × Bool)}

def flips (U : Word I (E × Bool)) (W : Word J (E × Bool)) (b c : Bool) :
    Finset (E × Bool) :=
  (univ.filter fun e => Sum.elim (fun _ : I => b) (fun _ : J => c) e = false).image
    (port U W)

theorem Pair.stable (h : Pair R U W) (b c : Bool) (p) :
    R p ∈ flips U W b c ↔ p ∈ flips U W b c := by
  simp only [flips,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i|j,he,hp⟩
    · refine ⟨.inl (U.next.symm i),he,R.injective ?_⟩
      change U.pos i = _ at hp
      change R (U.pos _) = _
      rw [← h.left,Equiv.apply_symm_apply,hp]
    refine ⟨.inr (W.next.symm j),he,R.injective ?_⟩
    change W.pos j = _ at hp
    change R (W.pos _) = _
    rw [← h.right,Equiv.apply_symm_apply,hp]
  rintro ⟨i|j,he,hp⟩
  · exact ⟨.inl (U.next i),he,(h.left i).trans (congrArg R hp)⟩
  exact ⟨.inr (W.next j),he,(h.right j).trans (congrArg R hp)⟩

def counts (U : Word I (E × Bool)) (W : Word J (E × Bool))
    (F : L → Finset (E × Bool)) (r : L × Bool × Bool) (T : Finset (I ⊕ J)) :
    E × Bool → ℕ :=
  rowUse (cycleChoice (flips U W r.2.1 r.2.2) (F r.1)) (T.image (port U W)) true

variable (F : L → Finset (E × Bool)) (r : L × Bool × Bool) (T : Finset (I ⊕ J))

theorem Pair.on_triangle (h : Pair R U W) {p : E × Bool} (hp : p ∈ trianglePorts R) :
    counts U W F r T p = useArc (F r.1) p := by
  have hno := mt (h.range p).mp (not_not.mpr hp)
  have h₁ : p ∉ flips U W r.2.1 r.2.2 := by
    intro hf
    obtain ⟨e,_,he⟩ := mem_image.mp hf
    exact hno ⟨e,he⟩
  have h₂ : p ∉ T.image (port U W) := by
    intro hf
    obtain ⟨e,_,he⟩ := mem_image.mp hf
    exact hno ⟨e,he⟩
  simp [counts,rowUse,cycleChoice,h₁,h₂,useArc]

private theorem Pair.match_side [DecidableEq I] [DecidableEq J] (h : Pair R U W) (e : I ⊕ J) :
    let X := fun a i => decide (U.pos i ∈ F a)
    let Y := fun a j => decide (W.pos j ∈ F a)
    cycleChoice (flips U W r.2.1 r.2.2) (F r.1) (port U W e) = true ↔ e ∈ selected X Y r := by
  intro X Y
  simp only [cycleChoice,flips,h.inj.mem_finset_image,
    selected,mem_filter,mem_univ,true_and]
  rcases r with ⟨a,b,c⟩
  cases e with
  | inl i => cases b <;> simp [port,X]
  | inr j => cases c <;> simp [port,Y]

theorem Pair.on_word [DecidableEq I] [DecidableEq J] (h : Pair R U W) (e : I ⊕ J) :
    let X := fun a i => decide (U.pos i ∈ F a)
    let Y := fun a j => decide (W.pos j ∈ F a)
    counts U W F r T (port U W e) ≤
      (if e ∈ selected X Y r then 1 else 0) + 2 * (if e ∈ T then 1 else 0) := by
  intro X Y
  simp only [counts,rowUse,h.match_side F r e,h.inj.mem_finset_image,X,Y]
  split_ifs <;> decide

theorem Pair.row_connected [DecidableEq I] [DecidableEq J] (h : Pair R U W)
    {q : E → A} (hq : Collapse R q) (hf : CapComplement R (F r.1))
    (hc : Connected (ends (fold U (fun a => q a.1)) (fold W (fun a => q a.1)))
      (selected (fun a i => decide (U.pos i ∈ F a)) (fun a j => decide (W.pos j ∈ F a)) r ∪ T)) :
    Connected (fun p : E × Bool => (p.1,(R p).1))
      (univ.filter fun p => 0 < counts U W F r T p) := by
  intro f he
  have hm : ∀ p ∈ trianglePorts R, f p.1 = f (R p).1 := by
    apply triangle_equal hf
    intro p hp ht
    exact he p (by simp [h.on_triangle F r T ht,useArc,hp])
  obtain ⟨g,hg⟩ := hq.lift f hm
  intro a b
  rw [← hg,← hg]
  refine hc g ?_ _ _
  intro e hen
  have hp : 0 < counts U W F r T (port U W e) := by
    simp only [counts,rowUse,h.match_side F r e,h.inj.mem_finset_image]
    rcases mem_union.mp hen with ht | ht
    · simp [ht]
    rw [if_pos ht]
    split <;> decide
  have hl := he (port U W e) (mem_filter.mpr ⟨mem_univ _,hp⟩)
  cases e <;> simp only [ends,fold,Function.comp_apply,h.left,h.right,hg] <;> exact hl

end
end RailBridge.CapWord
