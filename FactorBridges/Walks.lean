import FactorBridges.Residual

/-!
# Three walks with exact edge counts and prescribed turns

An edge of each factor gives a pair. The two edges can be far apart.
Their total use is odd in exactly two walks.
-/

namespace RailBridge.FactorBridges
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A K : Finset E}

open scoped Classical

omit [Fintype E] [DecidableEq E] in
theorem odd_count {f : Fin 3 → E → ℕ} (ht : ∀ e, (∑ j, f j e) = 2) (a b : E)
    (ho : Odd (f 0 a + f 0 b)) :
    (univ.filter fun j => Odd (f j a + f j b)).card = 2 := by
  have ha := ht a
  have hb := ht b
  rw [Fin.sum_univ_three] at ha hb
  rw [card_filter,Fin.sum_univ_three,if_pos ho]
  rw [Nat.odd_iff] at ho
  simp only [Nat.odd_iff]
  split_ifs <;> omega

omit [Fintype V] in
/-- A partition of the unused copies into two connected even sets
allows a prescribed first walk. -/
theorem add_first {p m : E → ℕ}
    (hp : ∀ e, p e + m e = 2)
    (he : ∀ v, Even (∑ e ∈ star g v, p e))
    (hc : Connected g (univ.filter fun e => 0 < p e))
    (hr : ∃ S, Connected (graph g m) S ∧ EvenState (graph g m) S ∧
      Connected (graph g m) Sᶜ ∧ EvenState (graph g m) Sᶜ) :
    ∃ f : Fin 3 → E → ℕ, f 0 = p ∧
      (∀ j v, Even (∑ e ∈ star g v, f j e)) ∧
      (∀ j, Connected g (univ.filter fun e => 0 < f j e)) ∧
      (∀ j e, f j e ≤ 2) ∧ (∀ e, (∑ j, f j e) = 2) := by
  obtain ⟨S,hc₁,he₁,hc₂,he₂⟩ := hr
  obtain ⟨hc₁',he₁'⟩ := project_walk hc₁ he₁
  obtain ⟨hc₂',he₂'⟩ := project_walk hc₂ he₂
  let f := ![p,useCount S,useCount Sᶜ]
  have ht (e) : ∑ i, f i e = 2 := by
    rw [Fin.sum_univ_three,add_assoc]
    exact (congrArg (p e + ·) (total_use S e)).trans (hp e)
  refine ⟨f,rfl,?_,?_,fun j e => ?_,ht⟩
  · intro j
    fin_cases j
    · exact he
    · exact he₁'
    exact he₂'
  · intro j
    fin_cases j
    · exact hc
    · exact hc₁'
    exact hc₂'
  rw [← ht e]
  exact single_le_sum (f := fun i => f i e) (fun _ _ => Nat.zero_le _) (mem_univ j)

omit [Fintype V] in
/-- Double the connectors and partition the copies that remain. -/
theorem walks_of_residual (ha : ∀ v, (A ∩ star g v).card = 2)
    (hK : K ⊆ Aᶜ) (hc : Connected g (A ∪ K))
    (hd : let H := graph g (leftOver A K)
          ∃ S, Connected H S ∧ EvenState H S ∧ Connected H Sᶜ ∧ EvenState H Sᶜ) :
    ∃ f : Fin 3 → E → ℕ,
      (∀ j v, Even (∑ e ∈ star g v, f j e)) ∧
      (∀ j, Connected g (univ.filter fun e => 0 < f j e)) ∧
      (∀ j e, f j e ≤ 2) ∧ (∀ e, (∑ j, f j e) = 2) ∧
      ∀ a b, ¬ (a ∈ A ↔ b ∈ A) → (univ.filter fun j => Odd (f j a + f j b)).card = 2 := by
  let p (e : E) := (if e ∈ A then 1 else 0) + 2 * (if e ∈ K then 1 else 0)
  have hsum (e : E) : p e + leftOver A K e = 2 := by
    by_cases h : e ∈ K
    · simp [p,leftOver,h,mem_compl.mp (hK h)]
    by_cases h' : e ∈ A <;> simp [p,leftOver,h,h']
  have he (v : V) : Even (∑ e ∈ star g v, p e) := by
    simp only [p,sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter]
    rw [inter_comm _ A,ha]
    exact (even_two).add (even_two.mul_right _)
  have hp : univ.filter (fun e => 0 < p e) = A ∪ K := by
    ext e
    by_cases h : e ∈ K <;> by_cases h' : e ∈ A <;> simp [p,h,h']
  obtain ⟨f,hf,he',hc',hu,hf'⟩ := add_first hsum he (by rwa [hp]) hd
  refine ⟨f,he',hc',hu,hf',fun a b hab => odd_count hf' a b ?_⟩
  rw [hf,Nat.odd_iff]
  by_cases h : a ∈ A
  · have hb : b ∉ A := fun hb => hab (iff_of_true h hb)
    simp only [p,h,hb,if_true,if_false]
    omega
  have hb : b ∈ A := by tauto
  simp only [p,h,hb,if_true,if_false]
  omega

/-- One factor has at most three components. The other factor is unrestricted.
Every pair from opposite factors has odd total use twice. -/
theorem three_walks (hg : Quartic g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (ha : ∀ v, (A ∩ star g v).card = 2) (hr : repairRank g A univ ≤ 2) :
    ∃ f : Fin 3 → E → ℕ,
      (∀ j v, Even (∑ e ∈ star g v, f j e)) ∧
      (∀ j, Connected g (univ.filter fun e => 0 < f j e)) ∧
      (∀ j e, f j e ≤ 2) ∧ (∀ e, (∑ j, f j e) = 2) ∧
      ∀ a b, ¬ (a ∈ A ↔ b ∈ A) → (univ.filter fun j => Odd (f j a + f j b)).card = 2 := by
  obtain ⟨K,hK,ht,hc,hm,hs⟩ := find_connectors hg hn hl h6 ha hr
  exact walks_of_residual ha hK hc (divide_left hg hn hl h6 ha hK ht hm hs)

#print axioms three_walks


end
end RailBridge.FactorBridges
