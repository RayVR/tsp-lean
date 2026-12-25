import ExchangeForest
import ExchangeRank

/-!
# A cut and a path for each of several paid edges

Exchange the colors of two rows on an even subset of the edges where
they differ. The sum of the deficits at a level has four contributions,
one for each direction and color. A positive increase forces a forest
in one direction. Each of its edges has a path in the other row.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V W E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {G : E → W × W} {x x' Y : E → Bool}
    {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ}
    {m : (E → Bool) → ℝ} {δ γ β : ℝ} {e f : E}

/-- An exchange can use either orientation of a costly coloring.
The two orientations have equal margin. -/
theorem LevelCharge.margin_flip [Fintype V] {C : V → (E → Bool) → ℝ}
    (hg : Quartic g) (Q : PairCharges g u C)
    (h : LevelCharge g G u r s w (fun a => (∑ v, C v a) + m a - γ) δ)
    (hx : Parity g x) : m (fun d => x d ^^ true) = m x := by
  let z d := x d ^^ true
  have hz : Parity g z := Parity.flip hg hx true
  have hr : cutState (z ∘ r) = cutState (x ∘ r) := cutState_flip (x ∘ r) true
  have hc (v) : C v z = C v x := Q.local_price v hz hx true (fun _ _ => rfl)
  have h₁ : color z true = color x false := by ext; simp [color,z]
  have h₂ : color z false = color x true := by ext; simp [color,z]
  have hi := (h.pair_levels hx hx hz hz hr hr 0 (by
    intro l hl P hp
    rw [Fintype.sum_bool,Fintype.sum_bool,h₁,h₂,zero_mul,add_zero,add_comm])).1
  have hj := (h.pair_levels hz hz hx hx hr.symm hr.symm 0 (by
    intro l hl P hp
    rw [Fintype.sum_bool,Fintype.sum_bool,h₁,h₂,zero_mul,add_zero,add_comm])).1
  simp only [hc] at hi hj
  change m z = m x
  linarith only [hi,hj]

#print axioms LevelCharge.margin_flip

private theorem exchange_set (h : ∀ d, Y d = true → x d ≠ x' d) (b) :
    color (fun d => x d ^^ Y d) b =
      (color x b \ color Y true) ∪ (color x' b ∩ color Y true) := by
  ext d
  by_cases hy : Y d = true
  · have hn := h _ hy
    cases ha : x d <;> cases hb : x' d <;> simp [color,ha,hb,hy] at hn ⊢
  have hh : Y d = false := by simpa using hy
  simp [color,hh]

private theorem one_direction {P : Finset E} (h : ∀ d, Y d = true → x d ≠ x' d)
    (hr : (∑ b, ((repairRank G (color x b) P : ℝ) + repairRank G (color x' b) P)) + β <
      ∑ b, ((repairRank G (color (fun d => x d ^^ Y d) b) P : ℝ) +
        repairRank G (color (fun d => x' d ^^ Y d) b) P)) :
    ∃ (b : Bool) (a z : E → Bool), ((a = x ∧ z = x') ∨ (a = x' ∧ z = x)) ∧
      let X := color a b \ color Y true
      let Z := color z b \ color Y true
      let K := color a b ∩ color Y true
      (repairRank G Z P : ℝ) + repairRank G (X ∪ K) P + β/4 <
        repairRank G X P + (repairRank G (Z ∪ K) P : ℝ) := by
  have h' : ∀ d, Y d = true → x' d ≠ x d := fun d hd => Ne.symm (h d hd)
  have hb : ∃ b, (repairRank G (color x b) P : ℝ) + repairRank G (color x' b) P + β/2 <
      (repairRank G (color (fun d => x d ^^ Y d) b) P : ℝ) +
        repairRank G (color (fun d => x' d ^^ Y d) b) P := by
    by_contra! hn
    rw [Fintype.sum_bool,Fintype.sum_bool] at hr
    linarith only [hn true,hn false,hr]
  obtain ⟨b,hb⟩ := hb
  rw [exchange_set h,exchange_set h'] at hb
  have he (j : E → Bool) :
      (color j b \ color Y true) ∪ (color j b ∩ color Y true) = color j b := by
    ext
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  by_contra! hn
  have h₁ := hn b x x' (.inl ⟨rfl,rfl⟩)
  have h₂ := hn b x' x (.inr ⟨rfl,rfl⟩)
  dsimp only at h₁ h₂
  rw [he] at h₁ h₂
  linarith only [h₁,h₂,hb]

/-- A single level must give a large connectivity value and a large
forest for the same exchange. A turn with a negative price change
increases the required size of the forest. -/
theorem LevelCharge.paid_exchange [Fintype V] [Fintype W] [DecidableEq W] [Nonempty W]
    {C : V → (E → Bool) → ℝ} (hg : Quartic g) (Q : PairCharges g u C)
    (h : LevelCharge g G u r s w (fun a => (∑ v, C v a) + m a - γ) δ)
    (hall : Connected G univ) (hd : ∀ a, m a ≤ if a e = a f then 3 * γ else 0)
    (hδ : 0 < δ) (hx : Parity g x) (hx' : Parity g x') (hm : δ < m x) (hm' : δ < m x')
    (hy : Parity g Y) (ho : ∀ j, Y (r j) = false) (hf : Y e ≠ Y f)
    (hs : ∀ d, Y d = true → x d ≠ x' d) :
    let F := univ.filter fun v => ∀ i ∈ star g v, x i ≠ x' i
    let τ := ∑ v ∈ F, (C v (fun d => x d ^^ Y d) - C v x)
    ∃ (l : ℝ) (P : Finset E), 0 ≤ l ∧ (∀ d, d ∈ P ↔ l < w d) ∧ P.Nonempty ∧
      (δ - τ) * P.card / 3 <
        (∑ b, exchangeRank G P (color x b ∩ color x' b)
          (color (fun d => x d ^^ x' d) true) (color Y true)) ∧
      ∃ (b : Bool) (a z : E → Bool), ((a = x ∧ z = x') ∨ (a = x' ∧ z = x)) ∧
        let X := color a b \ color Y true
        let Z := color z b \ color Y true
        let K := color a b ∩ color Y true
        ∃ T ⊆ K ∩ P, ∃ U ⊆ K ∩ P, Disjoint T U ∧ (δ - τ) * P.card / 12 < (U.card : ℝ) ∧
          Spans G ((Z ∪ Pᶜ) ∪ T) U ∧
          ∀ d ∈ U, ∃ v : W → Bool, v (G d).1 ≠ v (G d).2 ∧
            (∀ i ∈ ((X ∪ Pᶜ) ∪ T) ∪ U.erase d, v (G i).1 = v (G i).2) ∧
            ∃ i ∈ (Z \ X) ∩ P, v (G i).1 ≠ v (G i).2 := by
  intro F τ
  have he (a : E → Bool) (ha : δ < m a) : (a e ^^ Y e) ≠ (a f ^^ Y f) := by
    have hh : a e = a f := by
      by_contra hn
      have hh := hd a
      rw [if_neg hn] at hh
      exact (not_lt.mpr hh) (hδ.trans ha)
    rw [hh]
    exact (show ∀ b j k : Bool, j ≠ k → (b ^^ j) ≠ (b ^^ k) by decide) _ _ _ hf
  have hr (a : E → Bool) : (fun d => a d ^^ Y d) ∘ r = a ∘ r := by
    funext j
    simp [ho]
  have hc : (∑ v, C v (fun d => x d ^^ Y d)) + (∑ v, C v (fun d => x' d ^^ Y d)) =
      (∑ v, C v x) + (∑ v, C v x') + 2 * τ := Q.exchange_price hg hx hx' hy hs
  obtain ⟨l,P,hl,hp,hne,hcost⟩ := h.margin_pair hd hx hx' (hx.xor hy) (hx'.xor hy)
    (by rw [hr]) (by rw [hr]) (he x hm) (he x' hm') (β := (δ - τ)/3)
    (by linarith only [hc,hm,hm'])
  refine ⟨l,P,hl,hp,hne,?_,?_⟩
  · have hb := sum_le_sum (s := univ) fun b _ => exchangeRank.bound hall hs P b
    rw [sum_add_distrib (f := fun b =>
      (repairRank G (color x b) P : ℝ) + repairRank G (color x' b) P)] at hb
    linarith only [hb,hcost]
  obtain ⟨b,a,z,ha,ha'⟩ := one_direction hs hcost
  let X := color a b \ color Y true
  let Z := color z b \ color Y true
  let K := color a b ∩ color Y true
  obtain ⟨T,ht,U,hu,hdis,hsp,hcuts,hsize⟩ := exchange_forest hall X Z K P
  refine ⟨b,a,z,ha,T,ht,U,hu,hdis,?_,hsp,hcuts⟩
  have hsize' : (repairRank G X P : ℝ) + repairRank G (Z ∪ K) P ≤
      repairRank G Z P + (repairRank G (X ∪ K) P : ℝ) + U.card := by exact_mod_cast hsize
  dsimp only [X,Z,K] at hsize' ha'
  linarith only [hsize',ha']

#print axioms LevelCharge.paid_exchange

end
end RailBridge.Paired
