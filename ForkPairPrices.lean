import ForkTests

/-!
# Move a comparison from a parallel pair to an exterior edge

Let a,b be the two exterior edges at one end of a parallel pair.
Let c,d be the exterior edges at the other end. Compare one edge of
the pair with a reference bit. After contraction the comparison moves
to b. Its coefficient cannot increase.

The new price has nonpositive split sum and at least one split that
passes the test with state zero. Outside an explicit interval of the
original coefficient, two such splits exist.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

private theorem oriented_bits :
    ∀ a b c d : Bool, ∀ s : Fin 4, ∀ i : Bool,
    Even (a.toNat + b.toNat + c.toNat + d.toNat) → cutState ![a,b,c,d] = s →
    let j := if s = 0 ∨ s = 1 then i else !i
    Even (a.toNat + b.toNat + i.toNat + j.toNat) ∧
    Even (c.toNat + d.toNat + i.toNat + j.toNat) ∧
    (i = j ↔ s = 0 ∨ s = 1) ∧
    (a = b ↔ s = 0 ∨ s = 1) ∧
    cutState ![a,b,i,j] = (if i = a then ![0,0,2,2] else ![1,1,3,3] : Fin 4 → Fin 4) s ∧
    cutState ![c,d,i,j] = (if i = a then ![0,1,2,3] else ![1,0,3,2] : Fin 4 → Fin 4) s := by
  unfold cutState
  decide

/-- For the two choices of the color i, suppose the second costs at most
3d more than the bound for the first. Use the cheaper choice after the
comparison. Only the smaller of the coefficient and d remains. -/
private theorem two_options (a e : Bool) {lam d : ℝ}
    {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 3*d) :
    ∃ i : Bool, (if i = a then v else u) + lam * (2 - 3 * diff e i) ≤
      (if e = a then 0 else 3 * min lam d) - lam := by
  by_cases he : e = a
  · exact ⟨!a,by simp [diff,he]; linarith⟩
  have he' : e = !a := by cases e <;> cases a <;> simp_all
  rcases le_total lam d with h|h
  · refine ⟨!a,?_⟩
    simp only [diff,if_neg he,if_pos he',min_eq_left h,Bool.not_eq_self,if_false]
    linarith
  refine ⟨a,?_⟩
  simp only [diff,if_neg he,if_true,min_eq_right h]
  linarith

/-- The two exterior edges at each end have an order for which state two
costs at least as much as state three. Put the larger spread first. -/
theorem pair_comparison_prices {A B : Fin 4 → ℝ} (hA : PriceBound A) (hB : PriceBound B)
    (hB23 : B 3 ≤ B 2) (hAB : B 2 - B 3 ≤ A 2 - A 3)
    (W lam : ℝ) (hlam : 0 ≤ lam) :
    let l := (A 2 - A 3) / 3
    let m := (B 2 - B 3) / 3
    let α := min lam (l + m)
    let γ := min α (lam + (l - m) - α)
    ∃ z : Fin 4 → ℝ, 0 ≤ γ ∧ γ ≤ lam ∧
      z 1 + z 2 + z 3 ≤ 0 ∧ z 0 + 2 * z 3 ≤ 0 ∧
      z 0 + 2 * z 2 ≤ 3 * (lam - γ) ∧
      (lam ≤ l ∨ l + 2*m ≤ lam → PriceBound z) ∧
      ∀ (y : Fin 4 → Bool), Even (∑ k, (y k).toNat) → ∀ e : Bool,
      ∃ i j : Bool, Even ((y 0).toNat + (y 1).toNat + i.toNat + j.toNat) ∧
        Even ((y 2).toNat + (y 3).toNat + i.toNat + j.toNat) ∧
        (if i = j then 3*W else 0) + A (cutState ![y 0,y 1,i,j]) +
          B (cutState ![y 2,y 3,i,j]) + lam * (2 - 3 * diff e i) ≤
        W + z (cutState y) + γ * (2 - 3 * diff e (y 1)) := by
  intro l m α γ
  let S := -A 2 - A 3 - B 2 - B 3
  let β := min lam (l - m)
  let z : Fin 4 → ℝ := ![S + 2*W + 3*α - lam + γ, S + 3*m + 2*W + 3*β - lam + γ,
    A 3 + B 3 - W + 3*α - lam - 2*γ, A 3 + B 2 - W + γ - lam]
  have hlm : m ≤ l := by unfold m l; linarith only [hAB]
  have hm : 0 ≤ m := by unfold m; linarith only [hB23]
  have hb : 0 ≤ β := le_min hlam (sub_nonneg.mpr hlm)
  have hab : β ≤ α := min_le_min_left _ (by linarith only [hm])
  have ha : α ≤ lam := min_le_left _ _
  have ha' : α ≤ l+m := min_le_right _ _
  have hb' : β ≤ l-m := min_le_right _ _
  have hg : γ ≤ α := min_le_left _ _
  have hg' : γ ≤ lam + (l-m) - α := min_le_right _ _
  have hbg : β ≤ γ := le_min hab (by linarith only [ha,hb'])
  have hm' : 3*m = B 2 - B 3 := by unfold m; ring
  have hl' : 3*l = A 2 - A 3 := by unfold l; ring
  have hsum : z 1 + z 2 + z 3 ≤ 0 := by
    simp [z,S]
    linarith only [hl',hm',ha,hb']
  have h3 : z 0 + 2 * z 3 ≤ 0 := by
    simp [z,S]
    linarith only [hl',hm',hg']
  refine ⟨z,hb.trans hbg,hg.trans ha,hsum,h3,?_,?_,?_⟩
  · simp [z,S]
    linarith only [hl',hm',ha,ha']
  · intro hr
    have h2 : z 0 + 2 * z 2 ≤ 0 := by
      simp [z,S]
      have hγ : 3*α-lam-(l+m) ≤ γ := by
        apply le_min
        · linarith only [ha,ha']
        rcases hr with h|h <;> linarith only [h,ha,ha']
      linarith only [hγ,hl',hm']
    refine ⟨hsum,?_⟩
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> first
      | exact Or.inl h2 | exact Or.inl h3 | exact Or.inr h2 | exact Or.inr h3
      | exact (hi rfl).elim | exact (hj rfl).elim | exact (hij rfl).elim
  have ha₀ : A 0 + 2*A 3 ≤ 0 := by
    rcases hA.2 2 3 (by decide) (by decide) (by decide) with h|h <;> linarith
  have hb₀ : B 0 + 2*B 3 ≤ 0 := by
    rcases hB.2 2 3 (by decide) (by decide) (by decide) with h|h <;> linarith
  intro y hy e
  generalize hs : cutState y = s
  let U : Fin 4 → ℝ := ![S,S+3*m,A 3+B 3,A 3+B 2]
  let d : Fin 4 → ℝ := ![l+m,l-m,l+m,l-m]
  let P : Fin 4 → Fin 4 := ![1,1,3,3]
  let Q : Fin 4 → Fin 4 := ![1,0,3,2]
  let R : Fin 4 → Fin 4 := ![0,0,2,2]
  have hlow : A (P s) + B (Q s) - U s ≤ 0 := by
    fin_cases s <;> simp [P,Q,U,S] <;> linarith only [hA.1,hB.1,hb₀,hm']
  have hhigh : A (R s) + B s - U s ≤ 3 * d s := by
    fin_cases s <;> simp [R,U,S,d] <;> linarith only [hB.1,ha₀,hb₀,hm',hl']
  obtain ⟨i,hit⟩ := two_options (lam := lam) (y 0) e hlow hhigh
  have hv : cutState ![y 0,y 1,y 2,y 3] = s := by
    rw [show ![y 0,y 1,y 2,y 3] = y by funext k; fin_cases k <;> rfl,hs]
  rw [Fin.sum_univ_four] at hy
  obtain ⟨h1,h2,hij,h01,hx,hx'⟩ := oriented_bits _ _ _ _ _ i hy hv
  refine ⟨i,_,h1,h2,?_⟩
  rw [hx,hx',if_congr hij rfl rfl]
  have htotal : (if i = y 0 then A (R s) + B s - U s else A (P s) + B (Q s) - U s) =
      A ((if i = y 0 then ![0,0,2,2] else ![1,1,3,3] : Fin 4 → Fin 4) s) +
      B ((if i = y 0 then ![0,1,2,3] else ![1,0,3,2] : Fin 4 → Fin 4) s) - U s := by
    split
    · rw [show (![0,1,2,3] : Fin 4 → Fin 4) = id by decide]; rfl
    rfl
  rw [htotal] at hit
  suffices ht : (if s = 0 ∨ s = 1 then 3*W else 0) + U s +
      ((if e = y 0 then 0 else 3 * min lam (d s)) - lam) ≤
      W + z s + γ * (2 - 3 * diff e (y 1)) by linarith only [hit,ht]
  have he : e = y 1 ↔ ((e = y 0) ↔ s = 0 ∨ s = 1) := by
    rw [← h01]
    exact (by decide : ∀ i j k : Bool, i = k ↔ (i = j ↔ j = k)) e (y 0) (y 1)
  unfold diff
  rw [if_congr he rfl rfl]
  fin_cases s <;> by_cases h : e = y 0 <;> simp [d,z,U,h,show min lam (l+m) = α from rfl,
    show min lam (l-m) = β from rfl] <;> linarith only [hb,hbg,hg]

#print axioms pair_comparison_prices
end
end RailBridge.Paired
