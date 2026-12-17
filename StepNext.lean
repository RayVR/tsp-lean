import KeyBounds
import OrderedCycle

/-!
# Verification of the tour order

Each step goes to the next occupied position in cyclic order.
-/

namespace XorTour
open XorExpansion Node

variable {n : ℕ} (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool)

private theorem next_one {u v : Node n} (h : key P b x v = key P b x u + 1) :
    OrderedCycle.next (key P b x) u v := by
  refine ⟨fun e => ?_,fun w => ?_⟩
  · rw [e] at h
    omega
  · unfold OrderedCycle.Between
    omega

private theorem next_two {u v : Node n} (h : key P b x v = key P b x u + 2)
    (hg : ∀ w, key P b x w ≠ key P b x u + 1) :
    OrderedCycle.next (key P b x) u v := by
  refine ⟨fun e => ?_,fun w => ?_⟩
  · rw [e] at h
    omega
  · have := hg w
    unfold OrderedCycle.Between
    omega

private theorem next_block (v : Block n) :
    OrderedCycle.next (key P b x) (terminal v (direction P x v))
      (terminal (following v) (!(direction P x (following v)))) := by
  have h₁ : key P b x (terminal v (direction P x v)) = 67*blockNo v + 66 := by
    cases h : direction P x v <;> simp [key,raw,rank,h]
  have h₂ : key P b x (terminal (following v) (!(direction P x (following v)))) =
      67*blockNo (following v) := by
    cases h : direction P x (following v) <;> simp [key,raw,rank,h]
  rcases following_adjacent v with hv|⟨hv,h0⟩
  · exact next_one P b x (by omega)
  · refine ⟨fun e => ?_,fun w => ?_⟩
    · rw [e] at h₁
      omega
    · unfold OrderedCycle.Between
      have := key_lt P b x w
      omega

private theorem next_terminal (v : Block n) (t : Bool) :
    OrderedCycle.next (key P b x) (terminal v t) (step P b x (terminal v t)) := by
  rw [step]
  split
  · rename_i h
    subst t
    exact next_block _ _ _ _
  · rename_i h
    apply next_one
    cases t <;> cases he : direction P x v <;>
      simp [he,key,raw,rank,Fin.last] at h ⊢
    omega

private theorem next_guard (v : Block n) (k : Fin 17) :
    OrderedCycle.next (key P b x) (guardNode v k) (step P b x (guardNode v k)) := by
  apply next_one
  cases h : direction P x v
  · cases k using Fin.cases <;> simp [step,key,raw,rank,h]
    omega
  · cases k using Fin.lastCases with
    | last => rw [step,if_pos h,post_last]; norm_num [key,raw,rank,h, Fin.reduceFinMk]
    | cast j => rw [step,if_pos h,post_cast]; simp [key,raw,rank,h]; omega

private theorem next_left (w : Cell n) :
    OrderedCycle.next (key P b x) (left w) (step P b x (left w)) := by
  rw [step]
  split
  · rename_i h
    by_cases he : ∃ q, place P b x q = w
    · obtain ⟨q,hq⟩ := he
      rw [via_eq P b x hq]
      apply next_one
      simp [key,raw,rank,hq,h]
      omega
    · rw [via_none P b x he]
      apply next_two
      · simp [key,raw,rank,h]; omega
      intro u
      have hm := missing_key P b x w he u
      rw [show key P b x (left w)+1 = rank w.1 (direction P x w.1) (4*w.2.val+3) by
        simp [key,raw,rank,h]; omega]
      exact hm
  · rename_i h
    apply next_one
    simp [key,raw,rank,h]
    omega

private theorem next_right (w : Cell n) :
    OrderedCycle.next (key P b x) (right w) (step P b x (right w)) := by
  rw [step]
  split
  · rename_i h
    apply next_one
    simp [key,raw,rank,h]
    omega
  · rename_i h
    by_cases he : ∃ q, place P b x q = w
    · obtain ⟨q,hq⟩ := he
      rw [via_eq P b x hq]
      apply next_one
      simp [key,raw,rank,hq,h]
      omega
    · rw [via_none P b x he]
      apply next_two
      · simp [key,raw,rank,h]; omega
      intro u
      have hm := missing_key P b x w he u
      rw [show key P b x (right w)+1 = rank w.1 (direction P x w.1) (4*w.2.val+3) by
        simp [key,raw,rank,h]; omega]
      exact hm

theorem step_next (u : Node n) :
    OrderedCycle.next (key P b x) u (step P b x u) := by
  cases u with
  | terminal v t => exact next_terminal P b x v t
  | guardNode v k => exact next_guard P b x v k
  | left w => exact next_left P b x w
  | right w => exact next_right P b x w
  | clause q =>
    apply next_one
    cases h : direction P x (place P b x q).1 <;> simp [step,key,raw,rank,h] <;> omega

theorem next_iff (u v : Node n) :
    OrderedCycle.next (key P b x) u v ↔ v = step P b x u := by
  constructor
  · intro h
    exact OrderedCycle.next_unique _ (key_inj P b x) h (step_next P b x u)
  · rintro rfl
    exact step_next P b x u

#print axioms step_next
#print axioms next_iff
end XorTour
