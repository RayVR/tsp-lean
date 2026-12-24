import PaidPath
import TwoSwitches

/-!
# The two paths at a contracted vertex

Keep one specified pair at the vertex. Remove one edge from each pair.
If the remaining graph joins the ends of each removed edge, it supplies
two changes with independent effects on the comparison and the other mark.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t : V} {e f b : E} {r : Fin 4 → E}
    {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ} {T : Finset E}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ l : ℝ} {B : Finset V}

/-- One set of edges can supply the two paths. They may overlap.
The sum of the edge prices counts each common edge once. -/
theorem BalancedTest.two_paths
    (h : BalancedTest g u r s w (fun d => (∑ v, C v d) + l * (2 - 3 * diff (d e) (d f))) ρ p x H)
    (P : PairCharges g u C) (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (he : e ∈ star g u)
    {m : V → Fin 3} (hm : ∀ v, v ≠ t → ∀ j, j ≠ m v → P.a v j ≤ 0)
    (hf : P.d t 1 = f) (h3 : P.a t 2 ≤ 0)
    (hb : m t = 0 ∧ b = P.d t 2 ∨ m t = 1 ∧ b = P.d t 0)
    (ht : t ∉ B) (hK : ∀ d ∈ insert f (insert b T), (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hfT : f ∉ T) (hbT : b ∉ T) (hs : Spans (P.split m B) T {f,b}) :
    6 * ρ - 1 + w f + w b ≤ 5 * (∑ d ∈ T, w d) + ∑ v ∈ B, max 0 (P.a v (m v)) := by
  have hne : f ≠ b := by
    rw [← hf]
    rcases hb with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact (P.inj t).ne (by decide)
  let K := insert f (insert b T)
  have he' : e ∉ K := by
    intro hd
    simp [star,(hK e hd).1,(hK e hd).2] at he
  have hpath (d) (hd : d ∈ ({f,b} : Finset E)) : Spans (P.split m B) T {d} := by
    intro a ha i hi
    rw [mem_singleton.mp hi]
    exact hs a ha d hd
  obtain ⟨A,hA,hY⟩ := (hpath f (by simp)).even_through hfT
  obtain ⟨L,hL,hZ⟩ := (hpath b (by simp)).even_through hbT
  let Y d := decide (d ∈ insert f A)
  let Z d := decide (d ∈ insert b L)
  obtain ⟨_,hy,hy'⟩ := P.split_even hY
  obtain ⟨_,hz,hz'⟩ := P.split_even hZ
  have ho (d) (hd : d ∉ K) : Y d = false ∧ Z d = false := by
    simp only [K,mem_insert,not_or] at hd
    simp [Y,Z,hd.1,hd.2.1,mt (@hA d) hd.2.2,mt (@hL d) hd.2.2]
  have hfix (v) (hv : v ∉ B) :
      (Y (P.d v 0),Z (P.d v 0)) = (Y (P.d v (m v).succ),Z (P.d v (m v).succ)) := by
    simp only [Y,Z,hy' v hv,hz' v hv]
  have hzf : Z f = false := by simp [Z,hne,mt (@hL f) hfT]
  have hzb : Z b = true := by simp [Z]
  obtain ⟨k,hk,hzt⟩ : ∃ k : Fin 3, (m t = 0 ∧ k = 1 ∨ m t = 1 ∧ k = 0) ∧
      Z (P.d t 0) ≠ Z (P.d t k.succ) := by
    have heq := (Prod.mk.inj (hfix t ht)).2
    rcases hb with ⟨hm,hb⟩|⟨hm,hb⟩
    · refine ⟨1,.inl ⟨hm,rfl⟩,?_⟩
      rw [hm] at heq
      change Z (P.d t 0) = Z (P.d t 1) at heq
      change Z (P.d t 0) ≠ Z (P.d t 2)
      rw [heq,hf,← hb,hzf,hzb]
      decide
    refine ⟨0,.inr ⟨hm,rfl⟩,?_⟩
    change Z (P.d t 0) ≠ Z (P.d t 1)
    rw [← hb,hf,hzb,hzf]
    decide
  have hm' (v) (j : Fin 3) (hj : j ≠ m v) (hk' : (v,j) ≠ (t,k)) : P.a v j ≤ 0 := by
    by_cases hv : v = t
    · subst v
      have hne : j ≠ k := fun h => hk' (h ▸ rfl)
      rw [show j = 2 by rcases hk with h|h <;> omega]
      exact h3
    exact hm v hv j hj
  have hspan : Spans g T K := by
    intro a ha d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact hs (a ∘ Prod.fst) ha _ (by simp)
    rcases mem_insert.mp hd with rfl|hd
    · exact hs (a ∘ Prod.fst) ha _ (by simp)
    exact ha d hd
  have hh := h.independent_switches P hp hg hr hi hK hy hz ho
    (by change Y e ≠ Y f; rw [(ho e he').1]; simp [Y]) ((ho e he').2.trans hzf.symm) hzt hm' hfix
    ((subset_insert _ _).trans (subset_insert _ _)) hspan
  rw [sum_insert (by simp [hne,hfT]),sum_insert hbT] at hh
  linarith only [hh]

#print axioms BalancedTest.two_paths

end
end RailBridge.Paired
