import Rungs.Total
import SignedLoads

/-!
# One list for all signed edge prices
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}
    {I : Type} [Fintype I]

def Walk {W : Type} (L : I → W × W) : Prop :=
  (∀ f, parity f L = 0) ∧ Connected L univ

theorem signed_price (hg : Core g) (t : E → 𝔽) (v : V)
    {p : ℝ} (h : Cover g p)
    (c : City V → City V → ℝ) (cz : ∀ x, c x x = 0) :
    ∃ L : E × Slot → City V × City V, Walk L ∧
      price c L ≤ railRate p * (∑ e, horizontal g t c e) + rungRate p * ∑ x, vertical c x := by
  obtain ⟨M,O,hm,ho,hc',hM⟩ := cheap_pairs hg v (horizontal g t c) (vertical c) h
  obtain ⟨P,hP,hz⟩ := safe_choice hg hm v t ho
  obtain ⟨b,hb,hw⟩ := switch_rows hg (rows g t M O P) (pair_parity hg hm t O P)
    (fun b => (side_parity g t M O P b).trans hz) switch
    (fun e a => price c (rows g t M O P e a))
  let L (z : E × Slot) := rows g t M O P z.1 (b z.1) z.2
  refine ⟨L,⟨fun f => ?_,fun f hf => ?_⟩,?_⟩
  · rw [parity,Fintype.sum_prod_type]
    exact hb f
  · exact connected_rows hg hm hc' hP hb (fun i j => hf (i,j) (mem_univ _))
  · rw [total_price hg hm ho P t c cz] at hw
    have he : price c L = ∑ e, price c (rows g t M O P e (b e)) := Fintype.sum_prod_type _
    rw [he]
    linarith

variable {W : Type} [DecidableEq W] [Fintype W]

def copies (L : I → W × W) (w : I → ℕ) (x : W × W) :=
  ∑ i, if (L i).1 ≠ (L i).2 ∧ L i = x then w i else 0

theorem copies_price (L : I → W × W) (w : I → ℕ) (c : W → W → ℝ)
    (cz : ∀ x, c x x = 0) :
    (∑ x, (copies L w x : ℝ) * c x.1 x.2) = ∑ i, (w i : ℝ) * c (L i).1 (L i).2 := by
  simp only [copies,Nat.cast_sum,sum_mul,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : (L i).1 = (L i).2
  · simp [h,cz]
  simp [h]

/-- Exact edge multiplicities from signed prices. Diagonal slots have zero price. -/
theorem walk_list {A : Type} [Fintype A]
    (G : A → W × W) (w : A → ℕ) {d : ℕ} (hd : 0 < d)
    (h : ∀ c : W → W → ℝ, (∀ x, c x x = 0) →
      ∃ L : I → W × W, Walk L ∧ price c L ≤
        (∑ i, (w i : ℝ) * c (G i).1 (G i).2) / d) :
    ∃ q : ℕ, 0 < q ∧ ∃ L : Fin (d*q) → I → W × W, (∀ i, Walk (L i)) ∧
      ∀ c : W → W → ℝ, (∀ x, c x x = 0) →
        (∑ i, price c (L i)) = q * ∑ a, (w a : ℝ) * c (G a).1 (G a).2 := by
  classical
  let J := { L : I → W × W // Walk L }
  let N (j : J) := copies j.val (fun _ => 1)
  have cost (j : J) (c : W → W → ℝ) (cz : ∀ x, c x x = 0) :
      (∑ x, (N j x : ℝ) * c x.1 x.2) = price c j.val := by
    simp [N,copies_price _ _ _ cz,price]
  obtain ⟨q,hq,a,ha⟩ := signed_load d hd N (copies G w) (by
    intro y
    let c : W → W → ℝ := fun u v => if u = v then 0 else y (u,v)
    have cz (u) : c u u = 0 := if_pos rfl
    have val {B : Type} [Fintype B] (K : B → W × W) (b : B → ℕ) (x : W × W) :
        (copies K b x : ℝ) * y x = copies K b x * c x.1 x.2 := by
      rcases x with ⟨x,z⟩
      by_cases he : x = z
      · subst z
        have hv : copies K b (x,x) = 0 := by
          apply sum_eq_zero
          intro i _
          by_cases hi : K i = (x,x) <;> simp [hi]
        rw [hv]
        simp
      simp [c,he]
    obtain ⟨L,hL,hp⟩ := h c cz
    let j : J := ⟨L,hL⟩
    refine ⟨j,?_⟩
    simp only [N,div_mul_eq_mul_div,val,← sum_div]
    rw [copies_price _ _ _ cz,copies_price _ _ _ cz]
    simpa [j,price] using hp)
  refine ⟨q,hq,fun i => (a i).val,fun i => (a i).property,fun c cz => ?_⟩
  simp_rw [← cost _ c cz]
  rw [sum_comm,← copies_price G w c cz,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul,← Nat.cast_sum,ha,Nat.cast_mul,mul_assoc]

#print axioms signed_price
#print axioms walk_list

end
end RailBridge.Rungs
