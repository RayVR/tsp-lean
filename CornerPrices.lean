import EdgePrices
import KFiveBoundary

/-!
# The three laws on four ports give the two price inequalities

The laws use the split order 03, 02, 01. The price test uses the
order 01, 02, 03 after the state with four equal colors.
-/

namespace RailBridge.Paired
open Finset CutParityLaw
noncomputable section

/-- The probability of a price state in one of the three port laws. -/
def cornerState (s : Fin 3) (k : Fin 4) : ℝ :=
  mean (corner s) fun t => if cutState (parity t) = k then 1 else 0

theorem corner_uniform : cornerState 0 = omitState 0 := by
  funext k
  fin_cases k <;> simp +decide [cornerState,mean,corner,omitState,Fintype.sum_prod_type,
    Fintype.sum_bool,Fin.sum_univ_four,parity,stateBit,baseBit,cutState] <;> norm_num

theorem corner_tests {L : (Fin 4 → ℝ) → Prop}
    (h : ∀ s, L (cornerState s)) : RootTests L := by
  have h1 : cornerState 1 = fun k => (if k = 0 then 1/3 else 0) +
      (if k = 2 then 2/3 else 0) := by
    funext k
    fin_cases k <;> simp +decide [cornerState,mean,corner,Fintype.sum_prod_type,
      Fintype.sum_bool,Fin.sum_univ_four,parity,stateBit,baseBit,cutState] <;> norm_num
  have h2 : cornerState 2 = fun k => (if k = 0 then 1/3 else 0) +
      (if k = 3 then 2/3 else 0) := by
    funext k
    fin_cases k <;> simp +decide [cornerState,mean,corner,Fintype.sum_prod_type,
      Fintype.sum_bool,Fin.sum_univ_four,parity,stateBit,baseBit,cutState] <;> norm_num
  refine ⟨corner_uniform ▸ h 0,?_⟩
  intro i j hi hj hn
  have hc (t : Fin 4) (ht : t = 2 ∨ t = 3) :
      L (fun k => (if k = 0 then 1/3 else 0) + (if k = t then 2/3 else 0)) := by
    rcases ht with rfl|rfl
    · rw [← h1]; exact h 1
    · rw [← h2]; exact h 2
  have key : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b →
      (a = 2 ∨ a = 3) ∨ (b = 2 ∨ b = 3) := by decide
  rcases key i j hi hj hn with h'|h'
  · refine ⟨2/3,0,by norm_num,le_rfl,by norm_num,?_⟩
    unfold rootShare
    simpa using hc i h'
  · refine ⟨0,2/3,le_rfl,by norm_num,by norm_num,?_⟩
    unfold rootShare
    simpa using hc j h'

variable {I E : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool}
    {a : Fin 4 → E} {t : I → Pattern} {s : Fin 3}

theorem ports_state (hp : Projects p t (corner s))
    (hx : ∀ i j, parity (t i) j = x i (a j)) (k : Fin 4) :
    (∑ i, if cutState (x i ∘ a) = k then p i else 0) = cornerState s k := by
  unfold cornerState
  rw [hp.mean_eq]
  apply sum_congr rfl
  intro i _
  rw [show parity (t i) = x i ∘ a from funext (hx i)]
  simp [mul_ite]

theorem uniform_ports_sep [DecidableEq E] {S : Finset E} (ha : univ.image a = S)
    (hp : Projects p t (corner 0)) (hx : ∀ i j, parity (t i) j = x i (a j))
    {u v : E} (hu : u ∈ S) (hv : v ∈ S) (hn : u ≠ v) :
    sep p x u v = 2/3 := by
  rw [← ha] at hu hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  have hij : i ≠ j := fun e => hn (congrArg a e)
  have hd := (hp.difference_eq i j).trans (KFive.corner_xor hij)
  simp only [hx,difference] at hd
  refine Eq.trans ?_ hd
  apply sum_congr rfl
  intro w _
  by_cases h : x w (a i) = x w (a j) <;> simp [diff,h]

#print axioms corner_uniform
#print axioms corner_tests
#print axioms ports_state
#print axioms uniform_ports_sep
end
end RailBridge.Paired
