import Rungs.Connect
import Rungs.Save

/-!
# Aggregate cost before the switches
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}
    {O P : Finset E}

abbrev Edge (V E : Type) := V ⊕ E × 𝔽

def graph (g : E → V × V) (t : E → 𝔽) : Edge V E → City V × City V
  | .inl x => rung x
  | .inr (e,j) => rail (g e) (t e) j

def horizontal (g : E → V × V) (t : E → 𝔽) (c : City V → City V → ℝ) (e : E) :=
  ∑ j : 𝔽, c (rail (g e) (t e) j).1 (rail (g e) (t e) j).2

def vertical (c : City V → City V → ℝ) (v : V) := c (v,0) (v,1)

omit [DecidableEq V] [DecidableEq E] in
theorem graph_price (g : E → V × V) (t : E → 𝔽) (c : City V → City V → ℝ) :
    price c (graph g t) = (∑ e, horizontal g t c e) + ∑ x, vertical c x := by
  rw [price,Fintype.sum_sum_type,Fintype.sum_prod_type,add_comm]
  rfl

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem row_price (ho : O ⊆ M) (P : Finset E)
    (c : City V → City V → ℝ) (cz : ∀ x, c x x = 0) (e : E) :
    price c (rows g t M O P e false) + price c (rows g t M O P e true) =
    horizontal g t c e +
      (if e ∈ M then rungs g (vertical c) e + horizontal g t c e else 0) -
      2 * (if e ∈ O then horizontal g t c e - rungs g (vertical c) e else 0) := by
  by_cases hm : e ∈ M
  · by_cases hor : e ∈ O <;> by_cases hs : e ∈ P <;>
      simp [price,Fintype.sum_prod_type,Fintype.sum_bool,rows,hm,hor,hs,
        square,loop,horizontal,vertical,rung,rungs,layers,cz] <;> ring
  have hn : e ∉ O := fun h => hm (ho h)
  simp [price,Fintype.sum_prod_type,Fintype.sum_bool,rows,hm,hn,single,
    loop,horizontal,layers,cz,bit]

theorem total_price (hg : Core g) (hm : Perfect g M) (ho : O ⊆ M) (P : Finset E)
    (t : E → 𝔽) (c : City V → City V → ℝ) (cz : ∀ x, c x x = 0) :
    (∑ e, (price c (rows g t M O P e false) + price c (rows g t M O P e true))) =
      total g M O (horizontal g t c) (vertical c) := by
  have hs : (∑ e ∈ M, rungs g (vertical c) e) = ∑ x, vertical c x := by
    rw [← sum_coe_sort M]
    exact hm.sum hg.loopless _
  simp_rw [row_price ho P c cz]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,univ_inter,univ_inter,sum_add_distrib,hs,total,add_assoc]

#print axioms total_price

end
end RailBridge.Rungs
