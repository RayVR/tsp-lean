import TripleLines.Colors

/-!
# All six pairs on a common partition

Each even part of width six saves a third of a component
in each of three triples. Each pair occurs twice.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {k : E → Fin 4}
    {l : V → I} {T R J : Finset I} {H : Finset E}
variable {a b c : Fin 4}

def sixParts (g : E → V × V) (l : V → I) :=
  univ.filter fun i => Even (block l i).card ∧ (border g (block l i)).card = 6

omit [Fintype I] [DecidableEq I] in
private theorem three_times (P : Finset I) (w : I → Fin 4) :
    (P.filter fun i => w i ≠ 3).card + (P.filter fun i => w i ≠ 2).card +
    (P.filter fun i => w i ≠ 1).card + (P.filter fun i => w i ≠ 0).card = 3 * P.card := by
  simp only [card_filter,← sum_add_distrib]
  have he (d : Fin 4) : (if d ≠ 3 then 1 else 0 : ℕ) + (if d ≠ 2 then 1 else 0) +
      (if d ≠ 1 then 1 else 0) + (if d ≠ 0 then 1 else 0) = 3 := by
    revert d
    decide
  simp only [he,sum_const,smul_eq_mul,mul_comm]

variable {Y : Type} [DecidableEq Y] {f : Fin 3 × Bool → V → Y}

theorem six_gain (hp : Proper g k) (hw : WideTriples g k) (hn : 2 ≤ Fintype.card I)
    (hl : Function.Surjective l) (u : V)
    (hf : ∀ i, Respects g l (color (cut k i.1) i.2) (f i)) :
    2 * (∑ i, deficit (f i)) + 4 + (sixParts g l).card ≤
      2 * (Fintype.card I + evenCount l) ∧
    (2 * (∑ i, deficit (f i)) + 4 + (sixParts g l).card =
      2 * (Fintype.card I + evenCount l) → ∀ i, Even (block l i).card →
      ∀ d, (edges k d ∩ border g (block l i)).card ≠ 2) := by
  let P := sixParts g l
  have hm (i : I) (hi : i ∈ P) := (mem_filter.mp hi).2
  choose! w hw' using fun i (hi : i ∈ P) => missed_color hp hw (hm i hi).1 (hm i hi).2
  have one {a b c d : Fin 4} (h : ∀ i, i ≠ d ↔ i = a ∨ i = b ∨ i = c)
      {x y z : V → Y}
      (hx : Respects g l (edges k b ∪ edges k c) x)
      (hy : Respects g l (edges k a ∪ edges k c) y)
      (hz : Respects g l (edges k a ∪ edges k b) z) :
      6 * (deficit x + deficit y + deficit z) + 6 + 2 * (P.filter fun i => w i ≠ d).card ≤
        3 * (Fintype.card I + evenCount l) ∧
      (6 * (deficit x + deficit y + deficit z) + 6 + 2 * (P.filter fun i => w i ≠ d).card =
        3 * (Fintype.card I + evenCount l) → ∀ i, Even (block l i).card →
          (edges k a ∩ border g (block l i)).card ≠ 2) := by
    refine triple_gain hp (by rw [three_eq h]; exact hw d) hn hl u ?_ ?_ hx hy hz
    · intro i hi
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      obtain ⟨he,h6⟩ := hm i hi
      refine ⟨he,h6,?_,fun j => by rw [hw' i hi]; split <;> decide⟩
      rw [three_eq h]
      have ht := other_three k (border g (block l i)) d
      rw [hw' i hi,if_neg (Ne.symm hd)] at ht
      omega
    intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    have hm' : absent g k (block l i) (w i) := by
      intro e he he'
      have hs : 0 < (edges k (w i) ∩ border g (block l i)).card :=
        card_pos.mpr ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he'⟩,he⟩⟩
      simp [hw' i hi] at hs
    rcases (h _).mp hd with hh|hh|hh
    · exact .inl (hh ▸ hm')
    · exact .inr (.inl (hh ▸ hm'))
    · exact .inr (.inr (hh ▸ hm'))
  have pair (j : Fin 3) (b : Bool) (p q : Fin 4)
      (h : ∀ i, pattern j.succ i = b ↔ i = p ∨ i = q) :
      Respects g l (edges k p ∪ edges k q) (f (j,b)) := by
    rw [← color_pair j b p q h]
    exact hf (j,b)
  have h01 := pair 0 true 0 1 (by decide)
  have h02 := pair 1 true 0 2 (by decide)
  have h03 := pair 2 true 0 3 (by decide)
  have h12 := pair 2 false 1 2 (by decide)
  have h13 := pair 1 false 1 3 (by decide)
  have h23 := pair 0 false 2 3 (by decide)
  have h10 := pair 0 true 1 0 (by decide)
  have h20 := pair 1 true 2 0 (by decide)
  have h31 := pair 1 false 3 1 (by decide)
  have h32 := pair 0 false 3 2 (by decide)
  obtain ⟨h₁,t₁⟩ := one (d := 3) (by decide) h12 h02 h01
  obtain ⟨h₂,t₂⟩ := one (d := 2) (by decide) h03 h13 h10
  obtain ⟨h₃,t₃⟩ := one (d := 1) (by decide) h03 h23 h20
  obtain ⟨h₄,t₄⟩ := one (d := 0) (by decide) h12 h32 h31
  have := three_times P w
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool]
  generalize hP : sixParts g l = Q
  change P = Q at hP
  subst Q
  refine ⟨by omega,fun heq i hi d => ?_⟩
  fin_cases d
  · exact t₁ (by omega) i hi
  · exact t₂ (by omega) i hi
  · exact t₃ (by omega) i hi
  exact t₄ (by omega) i hi

#print axioms six_gain

end
end RailBridge.PairRank
