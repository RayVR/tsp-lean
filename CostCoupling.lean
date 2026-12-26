import MixedFarkas

/-!
# Joint prices with prescribed state laws

Each action determines one state. Only specified pairs of actions can meet.
A bounded price test gives optimal weights and dual prices at the same value.
-/

namespace RailBridge.Interface
open Finset
open scoped Matrix
noncomputable section

variable {D P : Type} [Fintype D] [Fintype P]

private theorem transpose_sum (A : P → D → ℝ) (z : P → ℝ) (u : D → ℝ) :
    (∑ i, z i * (A i ⬝ᵥ u)) = ∑ j, (∑ i, z i * A i j) * u j := by
  simp only [dotProduct,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

/-- A feasible dual with a finite upper bound has a primal solution at the same value. -/
private theorem optimum (A : P → D → ℝ) (c : P → ℝ) (b : D → ℝ)
    (u₀ : D → ℝ) (h₀ : ∀ i, A i ⬝ᵥ u₀ ≤ c i)
    (B : ℝ) (hB : ∀ u : D → ℝ, (∀ i, A i ⬝ᵥ u ≤ c i) → b ⬝ᵥ u ≤ B) :
    ∃ (z : P → ℝ) (u : D → ℝ),
      (∀ i, 0 ≤ z i) ∧ (∀ v : D → ℝ, (∑ i, z i * (A i ⬝ᵥ v)) = b ⬝ᵥ v) ∧
      (∀ i, A i ⬝ᵥ u ≤ c i) ∧ (∑ i, z i * c i) = b ⬝ᵥ u := by
  classical
  let F := D ⊕ P ⊕ Unit
  let H := P ⊕ (D ⊕ D) ⊕ P ⊕ Unit
  let col (j : D) : F → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun i => A i j) (fun _ => -b j))
  let g : H → F → ℝ := Sum.elim
    (fun i => Sum.elim (A i) (Sum.elim (fun _ => 0) (fun _ => c i)))
    (Sum.elim (Sum.elim col (fun j => -col j))
      (Sum.elim (fun i => Sum.elim (fun _ => 0)
          (Sum.elim (fun k => if k = i then 1 else 0) (fun _ => 0)))
        (fun _ => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))))
  let f : Unit → F → ℝ :=
    fun _ => Sum.elim (fun j => -b j) (Sum.elim (fun i => -c i) (fun _ => 0))
  have halt (d : F → ℝ) (hd : ∀ i, 0 ≤ g i ⬝ᵥ d) : ∃ t, f t ⬝ᵥ d ≤ 0 := by
    let r (j : D) := d (.inl j)
    let z (i : P) := d (.inr (.inl i))
    let t := d (.inr (.inr ()))
    have ht : 0 ≤ t := by
      simpa [F,g,dotProduct,Fintype.sum_sum_type,t] using hd (.inr (.inr (.inr ())))
    have hz (i : P) : 0 ≤ z i := by
      simpa [F,g,dotProduct,Fintype.sum_sum_type,z,ite_mul] using hd (.inr (.inr (.inl i)))
    have hr (i : P) : 0 ≤ A i ⬝ᵥ r + c i * t := by
      simpa [F,g,dotProduct,Fintype.sum_sum_type,r,t] using hd (.inl i)
    have he (j : D) : (∑ i, z i * A i j) = b j * t := by
      have hcol : col j ⬝ᵥ d = 0 :=
        le_antisymm (by simpa [g] using hd (.inr (.inl (.inr j)))) (hd (.inr (.inl (.inl j))))
      simp [F,col,dotProduct,Fintype.sum_sum_type,neg_mul] at hcol
      simp only [z,t,mul_comm _ (A _ _)]
      linarith
    refine ⟨(),?_⟩
    suffices h : 0 ≤ b ⬝ᵥ r + ∑ i, z i * c i by
      simp [F,f,dotProduct,Fintype.sum_sum_type,neg_mul,sum_neg_distrib]
      simp only [dotProduct,r,z,mul_comm _ (c _)] at h
      linarith
    rcases ht.eq_or_lt with h|h
    · have hz' : 0 ≤ ∑ i, z i * c i := by
        have hu := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h₀ i) (hz i)
        simpa [transpose_sum A z u₀,he,← h] using hu
      apply add_nonneg _ hz'
      by_contra! hn
      obtain ⟨n,hN⟩ := exists_nat_gt ((B - b ⬝ᵥ u₀) / -(b ⬝ᵥ r))
      rw [div_lt_iff₀ (neg_pos.mpr hn)] at hN
      have hu := hB (u₀ - (n : ℝ) • r) fun i => by
        rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
        have hi : 0 ≤ A i ⬝ᵥ r := by simpa [← h] using hr i
        exact (sub_le_self _ (by positivity)).trans (h₀ i)
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul] at hu
      linarith
    · have hu := sum_nonneg (s := univ) fun i _ => mul_nonneg (hz i) (hr i)
      simp only [mul_add,sum_add_distrib,transpose_sum A z r,he] at hu
      apply nonneg_of_mul_nonneg_left _ h
      rw [add_mul,dotProduct,sum_mul,sum_mul]
      convert hu using 1
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · exact sum_congr rfl fun _ _ => by ring
  obtain ⟨w,q,hw,_,hq,he⟩ := MixedFarkas.mixed_alternative g f halt
  rw [Fintype.sum_unique] at hq
  let z (i : P) := w (.inl i)
  let u (j : D) := w (.inr (.inl (.inl j))) - w (.inr (.inl (.inr j)))
  have hpr (j : D) : (∑ i, z i * A i j) = b j := by
    have h := he (.inl j)
    simp [H,g,col,f,Fintype.sum_sum_type,hq] at h
    unfold z
    linarith
  have hdu (i : P) : A i ⬝ᵥ u ≤ c i := by
    have h := he (.inr (.inl i))
    simp [H,g,col,f,Fintype.sum_sum_type,hq,mul_ite,mul_neg] at h
    simp only [dotProduct,u,mul_sub,sum_sub_distrib]
    simp only [mul_comm (A i _)]
    linarith only [h,hw (.inr (.inr (.inl i)))]
  refine ⟨z,u,fun i => hw (.inl i),fun v => by rw [transpose_sum]; simp [hpr,dotProduct],
    hdu,le_antisymm ?_ ?_⟩
  · have h := he (.inr (.inr ()))
    simp [H,g,col,f,Fintype.sum_sum_type,mul_neg] at h
    simp only [dotProduct,z,u,mul_sub,sum_sub_distrib,mul_comm (b _),sub_mul]
    linarith only [h,hw (.inr (.inr (.inr ())))]
  · have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hdu i) (hw (.inl i))
    change (∑ i, z i * (A i ⬝ᵥ u)) ≤ ∑ i, z i * c i at h
    rw [transpose_sum] at h
    simpa only [hpr,dotProduct] using h


variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    {p : I → ℝ} {q : J → ℝ} {l : X → I} {r : Y → J} {R : X → Y → Prop}
    {a : X → ℝ} {b : Y → ℝ} {B : ℝ}

open Classical

/-- The two state laws evaluate a pair of state prices. -/
def mean (p : I → ℝ) (q : J → ℝ) (u : I → ℝ) (v : J → ℝ) :=
  (∑ i, p i * u i) + ∑ j, q j * v j

/-- Weights on compatible actions. The law of the two states can vary.
Tests against all functions prescribe the separate marginals. -/
def Law (p : I → ℝ) (q : J → ℝ) (l : X → I) (r : Y → J) (R : X → Y → Prop)
    (z : {e : X × Y // R e.1 e.2} → ℝ) : Prop :=
  (∀ e, 0 ≤ z e) ∧ ∀ u v, (∑ e, z e * (u (l e.val.1) + v (r e.val.2))) = mean p q u v

/-- Pay the actual cost of a compatible pair. -/
def Pays (p : I → ℝ) (q : J → ℝ) (l : X → I) (r : Y → J) (R : X → Y → Prop)
    (c : X → Y → ℝ) (B : ℝ) : Prop :=
  ∃ z, Law p q l r R z ∧ (∑ e, z e * c e.val.1 e.val.2) ≤ B

theorem Pays.bound {c : X → Y → ℝ} (h : Pays p q l r R c B) (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ x y, R x y → u (l x) + v (r y) ≤ c x y) : mean p q u v ≤ B := by
  obtain ⟨z,⟨hz,he⟩,hc⟩ := h
  rw [← he]
  exact (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hu _ _ e.property) (hz e)).trans hc

/-- If the dual is bounded, optimal action weights and state prices exist.
No initial coupling is necessary. -/
theorem optimal_prices {c : X → Y → ℝ}
    (hB : ∀ u v, (∀ x y, R x y → u (l x) + v (r y) ≤ c x y) → mean p q u v ≤ B) :
    ∃ z u v, Law p q l r R z ∧ (∀ x y, R x y → u (l x) + v (r y) ≤ c x y) ∧
      (∑ e, z e * c e.val.1 e.val.2) = mean p q u v := by
  let P := {e : X × Y // R e.1 e.2}
  let d (e : P) := c e.val.1 e.val.2
  let A (e : P) : I ⊕ J → ℝ := Sum.elim (fun i => if i = l e.val.1 then 1 else 0)
    (fun j => if j = r e.val.2 then 1 else 0)
  have hA (e : P) (w : I ⊕ J → ℝ) :
      A e ⬝ᵥ w = w (.inl (l e.val.1)) + w (.inr (r e.val.2)) := by
    simp [A,dotProduct,Fintype.sum_sum_type,ite_mul]
  have hm (w : I ⊕ J → ℝ) :
      Sum.elim p q ⬝ᵥ w = mean p q (fun i => w (.inl i)) (fun j => w (.inr j)) := by
    simp [dotProduct,mean,Fintype.sum_sum_type]
  let w₀ : I ⊕ J → ℝ := Sum.elim (fun _ => -∑ e, |d e|) (fun _ => 0)
  have hw₀ (e : P) : A e ⬝ᵥ w₀ ≤ d e := by
    rw [hA]
    simp only [w₀,Sum.elim_inl,Sum.elim_inr,add_zero]
    exact (neg_le_neg (single_le_sum (f := fun i => |d i|) (fun i _ => abs_nonneg _)
      (mem_univ e))).trans (neg_abs_le _)
  have hb (w : I ⊕ J → ℝ) (hw : ∀ e, A e ⬝ᵥ w ≤ d e) : Sum.elim p q ⬝ᵥ w ≤ B := by
    rw [hm]
    apply hB
    intro x y h
    simpa only [hA,d] using hw ⟨(x,y),h⟩
  obtain ⟨z,w,hz,he,hw,hc⟩ := optimum A d (Sum.elim p q) w₀ hw₀ B hb
  refine ⟨z,fun i => w (.inl i),fun j => w (.inr j),⟨hz,?_⟩,?_,by rwa [hm] at hc⟩
  · intro u v
    simpa only [hA,hm,Sum.elim_inl,Sum.elim_inr] using he (Sum.elim u v)
  · intro x y h
    simpa only [hA,d] using hw ⟨(x,y),h⟩

/-- An exact test. If the tables admit no joint law, the state prices are unbounded. -/
theorem pays_iff {c : X → Y → ℝ} :
    Pays p q l r R c B ↔
    ∀ u v, (∀ x y, R x y → u (l x) + v (r y) ≤ c x y) → mean p q u v ≤ B := by
  refine ⟨Pays.bound, fun h => ?_⟩
  obtain ⟨z,u,v,hz,hu,he⟩ := optimal_prices h
  exact ⟨z,hz,he.trans_le (h u v hu)⟩

#print axioms optimal_prices
#print axioms pays_iff

end
end RailBridge.Interface
