import PortLabels
import LabelRank

/-!
# One missing value of a sum of component labels

A binary charge has zero sum on each class component. Thus a charge of one at a
specified vertex recovers the sum of the labels there. A class with no root
edge permits a free choice of its value at the root.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → Option V × Option V} {S : I → Finset E}
    {w : Option V → ZMod 2} {z : I → Option V → ZMod 2}

omit [DecidableEq V] in
private theorem charge_recovers (hw : ∑ v, w v = 0) (hz : ∀ i, ∑ v, w v * z i v = 0)
    {s : Option V} (hs : w s = 1) {a : ZMod 2}
    (h : ∀ v, v ≠ s → w v ≠ 0 → ∑ i, z i v = a) :
    ∑ i, z i s = a := by
  have total : ∑ v, w v * ((∑ i, z i v) - a) = 0 := by
    simp only [mul_sub,mul_sum,sum_sub_distrib,← sum_mul,hw,zero_mul,sub_zero]
    rw [sum_comm]
    exact sum_eq_zero (fun i _ => hz i)
  rw [sum_eq_single_of_mem s (mem_univ _) (fun v _ hn => ?_),hs,one_mul] at total
  · exact sub_eq_zero.mp total
  · by_cases hv : w v = 0
    · simp [hv]
    · rw [h v hn hv,sub_self,mul_zero]

omit [Fintype V] in
private theorem adjust_unused [DecidableEq I]
    (hsep : Separates g S (fun (_ : Unit) _ => (1 : ZMod 2)))
    (hz : ∀ i, Flat g (S i) (z i))
    {j : I} (hj : ∀ e ∈ star g none, e ∉ S j)
    {a : ZMod 2} (ha : ∀ v, ∑ i, z i (some v) = a) :
    ∀ i u v, z i (some u) = z i (some v) := by
  let d := a - ∑ i, z i none
  let y := fun i v => z i v + if i = j then (if v = none then d else 0) else 0
  have hi (i) (e) (he : e ∈ S i) : y i (g e).1 = y i (g e).2 := by
    dsimp only [y]
    rw [hz i e he]
    by_cases heq : i = j
    · subst i
      have hno : e ∉ star g none := fun h => hj e h he
      rcases h : g e with ⟨_|v,_|t⟩ <;> simp [star,h] at hno ⊢
    · simp [heq]
  have ht (v) : ∑ i, y i v = a := by
    cases v with
    | none => simp [y,sum_add_distrib,d]
    | some v => simpa [y] using ha v
  intro i u v
  have h := hsep y hi (fun _ a b => by simp only [one_mul,ht]) i (some u) (some v)
  simpa [y] using h

theorem charge_constants [DecidableEq I]
    (hsep : Separates g S (fun (_ : Unit) _ => (1 : ZMod 2)))
    (hw : ∑ v, w v = 0) (hz : ∀ i, Flat g (S i) (z i))
    (hzero : ∀ i, ∑ v, w v * z i v = 0)
    {s : Option V} (hs : w s = 1)
    (hr : s ≠ none → w none = 0 ∧ ∃ j, ∀ e ∈ star g none, e ∉ S j)
    {a : ZMod 2} (ha : ∀ v, some v ≠ s → ∑ i, z i (some v) = a) :
    ∀ i u v, z i (some u) = z i (some v) := by
  have h := charge_recovers hw hzero hs (a := a) (by
    rintro (_|v) hn hw'
    · exact (hw' (hr (Ne.symm hn)).1).elim
    · exact ha v hn)
  have ht (v) : ∑ i, z i (some v) = a := by
    by_cases hv : some v = s
    · rw [hv,h]
    exact ha v hv
  rcases s with _|s
  · have hall : ∀ v, ∑ i, z i v = a := by rintro (_|v); exact h; exact ht v
    exact fun i u v => hsep z hz (fun _ u v => by simp only [one_mul,hall]) i (some u) (some v)
  obtain ⟨j,hj⟩ := (hr (by simp)).2
  exact adjust_unused hsep hz hj ht

#print axioms charge_constants
end
end RailBridge.Paired
