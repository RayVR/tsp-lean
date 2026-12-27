import TurnJoins.Match

/-!
# Equal list lengths and aligned colors

Repeat each list by the multiplier of the other list.
Align the four states and reverse one pair of colors when necessary.
-/

namespace RailBridge.FactorSwap
open Finset Paired
noncomputable section

variable {V W E J K : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [Fintype K] {g : E → V × V} {h : E → W × W}
    {X : Finset E} {m n : ℕ} {x : J → E → Bool}

theorem TurnList.times (ht : TurnList g X m x)
    (hc : ∀ P, (∑ j, pairCost h (x j) P) ≤ 199*m*P.card) (hn : 0 < n) :
    let y := fun j : J × Fin n => x j.1
    TurnList g X (m*n) y ∧ ∀ P, (∑ j, pairCost h (y j) P) ≤ 199*(m*n)*P.card := by
  intro y
  refine ⟨⟨Nat.mul_pos ht.pos hn,?_,fun j => ht.even j.1,?_⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,ht.size,mul_assoc]
  · intro v a ha b hb hne
    simp only [y,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← mul_sum,ht.counts v a ha b hb hne]
    ring
  intro P
  simp only [y,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
  exact (Nat.mul_le_mul_left n (hc P)).trans_eq (by ring)

theorem TurnList.permute (ht : TurnList g X m x)
    (hc : ∀ P, (∑ j, pairCost h (x j) P) ≤ 199*m*P.card) (e : K ≃ J) :
    TurnList g X m (x ∘ e) ∧ ∀ P, (∑ j, pairCost h ((x ∘ e) j) P) ≤ 199*m*P.card := by
  refine ⟨⟨ht.pos,(Fintype.card_congr e).trans ht.size,fun j => ht.even (e j),?_⟩,?_⟩
  · intro v a ha b hb hne
    exact (e.sum_comp fun j => jump (x j a) (x j b)).trans (ht.counts v a ha b hb hne)
  exact fun P => (e.sum_comp fun j => pairCost h (x j) P).le.trans (hc P)

theorem TurnList.reverse (hg : Quartic g) (ht : TurnList g X m x)
    (hc : ∀ P, (∑ j, pairCost h (x j) P) ≤ 199*m*P.card) (z : J → Bool) :
    let y := fun j d => x j d ^^ z j
    TurnList g X m y ∧ ∀ P, (∑ j, pairCost h (y j) P) ≤ 199*m*P.card := by
  intro y
  refine ⟨⟨ht.pos,ht.size,fun j => (ht.even j).flip hg (z j),?_⟩,?_⟩
  · intro v a ha b hb hne
    rw [← ht.counts v a ha b hb hne]
    refine sum_congr rfl fun j _ => ?_
    unfold y
    cases x j a <;> cases x j b <;> cases z j <;> rfl
  intro P
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (hc P)
  have hh (b : Bool) : color (y j) b = color (x j) (b ^^ z j) := by
    ext d
    simp only [color,y,mem_filter,mem_univ,true_and]
    cases x j d <;> cases b <;> cases z j <;> decide
  simp only [pairCost,hh,Fintype.sum_bool]
  cases z j
  · rfl
  exact add_comm _ _

section

variable [DecidableEq W] {a : E → Option V × Option V} {b : E → Option W × Option W}

theorem FitsTurns.align (ha : Quartic a) (hs : star a none = star b none)
    (r : V) (ht : FitsTurns a X (interior a r)) (hu : FitsTurns b X b) :
    ∃ (J : Type) (_ : Fintype J) (m : ℕ) (x y : J → E → Bool),
      TurnList a X m x ∧ TurnList b X m y ∧
      (∀ P, (∑ j, pairCost (interior a r) (x j) P) ≤ 199*m*P.card) ∧
      (∀ P, (∑ j, pairCost b (y j) P) ≤ 199*m*P.card) ∧
      ∀ j, ∀ d ∈ star a none, x j d = y j d := by
  obtain ⟨J,_,m,x,hx,px⟩ := ht
  obtain ⟨K,_,n,y,hy,py⟩ := hu
  obtain ⟨l,hl⟩ := hx.times px hy.pos
  obtain ⟨u,hu⟩ := hy.times py hx.pos
  rw [mul_comm n m] at u hu
  obtain ⟨p,hp⟩ := number_star _ (ha.degree none)
  obtain ⟨e,z,he⟩ := l.matching u (a := p) hp ⟨hp.1,hp.2.trans hs⟩
  obtain ⟨t,h₁⟩ := l.reverse ha hl z
  obtain ⟨w,h₂⟩ := u.permute hu e
  exact ⟨_,inferInstance,_,_,_,t,w,h₁,h₂,he⟩

end

#print axioms FitsTurns.align

end
end RailBridge.FactorSwap
