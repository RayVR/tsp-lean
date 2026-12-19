import OpenShore
import ParityRepairs

/-!
# Connected degree-cut rules

A binary parity law uses each internal edge with probability one half.
The partition inequalities give a connected repair rule for one corner.
Three corner rules then give a connector.
-/

namespace CutParityLaw

open Finset
open RailBridge

noncomputable section

variable {I B : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype B] [DecidableEq B]

/-- A binary parity law for one corner before repairs. -/
structure ParityRule (u : Fin 4 → I × Fin 4)
    (e : B → (I × Fin 4) × (I × Fin 4)) (k : Fin 3)
    {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (r : Ω → Pattern)
    (t : Ω → I → Pattern) (S : Ω → Finset B) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1
  root : Projects μ r (corner k)
  outputs : ∀ i, ∃ w, Projects μ (fun x => t x i) w ∧
    Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2 / 3
  half : ∀ b, (∑ x, if b ∈ S x then μ x else 0) = 1 / 2
  all_connected : Connected (lower e) univ
  partition : PartitionBounds (fun _ : Ω => lower e) S μ (fun _ => 1 / 12)
  even : ∀ x (f : I × Fin 4 → Bool),
    Even ((∑ i, pins (t x i) (fun j => f (i,j))) +
      (crossing e (fun b => if b ∈ S x then 1 else 0) f + pins (r x) (f ∘ u)))

private theorem product_projects {Ω J : Type} [Fintype Ω] [Fintype J]
    {μ : Ω → ℝ} {z : J → ℝ} {q : Ω → Pattern} {w : Fin 4 → Bool → ℝ}
    (hz : ∑ j, z j = 1) (hq : Projects μ q w) :
    Projects (fun y : J × Ω => z y.1 * μ y.2) (fun y => q y.2) w := by
  intro s b
  rw [Fintype.sum_prod_type]
  calc
    (∑ j, ∑ x, if q x = (s,b) then z j * μ x else 0) =
        ∑ j, z j * ∑ x, if q x = (s,b) then μ x else 0 := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases h : q x = (s,b) <;> simp [h]
    _ = ∑ j, z j * w s b := by rw [hq s b]
    _ = w s b := by rw [← sum_mul,hz,one_mul]

omit [Fintype B] in
private theorem multiplicity_value {Ω J : Type} [Fintype Ω] [Fintype J]
    {S : Ω → Finset B} {m : J → Ω → B → ℕ}
    (hm : ∀ j x b, m j x b ≤ 2)
    (hp : ∀ j x b, Odd (m j x b) ↔ b ∈ S x) (j x b) :
    m j x b = (if b ∈ S x then 1 else 0) +
      2 * (if m j x b = 2 then 1 else 0) := by
  by_cases hb : b ∈ S x
  · have hodd := (hp j x b).mpr hb
    have hcases : m j x b = 0 ∨ m j x b = 1 ∨ m j x b = 2 := by
      have hle := hm j x b
      omega
    rcases hcases with hzero | hone | htwo
    · rw [hzero] at hodd
      obtain ⟨c,hc⟩ := hodd
      omega
    · simp [hb,hone]
    · rw [htwo] at hodd
      obtain ⟨c,hc⟩ := hodd
      omega
  · have hnot : ¬Odd (m j x b) := mt (hp j x b).mp hb
    have hone : m j x b ≠ 1 := by
      intro heq
      apply hnot
      exact ⟨0,by omega⟩
    have hcases : m j x b = 0 ∨ m j x b = 2 := by
      have hle := hm j x b
      omega
    rcases hcases with hzero | htwo
    · simp [hb,hzero]
    · simp [hb,htwo]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem crossing_multiplicity {Ω J : Type} [Fintype Ω] [Fintype J]
    {e : B → (I × Fin 4) × (I × Fin 4)} {S : Ω → Finset B}
    {m : J → Ω → B → ℕ} (hm : ∀ j x b, m j x b ≤ 2)
    (hp : ∀ j x b, Odd (m j x b) ↔ b ∈ S x) (j x)
    (f : I × Fin 4 → Bool) :
    ∃ d, crossing e (m j x) f =
      crossing e (fun b => if b ∈ S x then 1 else 0) f + 2 * d := by
  let d := ∑ b, if f (e b).1 ≠ f (e b).2 then
    (if m j x b = 2 then 1 else 0) else 0
  refine ⟨d,?_⟩
  unfold crossing d
  calc
    (∑ b, if f (e b).1 ≠ f (e b).2 then m j x b else 0) =
        ∑ b, ((if f (e b).1 ≠ f (e b).2 then
          (if b ∈ S x then 1 else 0) else 0) +
          2 * (if f (e b).1 ≠ f (e b).2 then
            (if m j x b = 2 then 1 else 0) else 0)) := by
      apply sum_congr rfl
      intro b _
      have hv := multiplicity_value hm hp j x b
      by_cases hcut : f (e b).1 ≠ f (e b).2
      · simpa only [if_pos hcut] using hv
      · simp [hcut]
    _ = (∑ b, if f (e b).1 ≠ f (e b).2 then
          (if b ∈ S x then 1 else 0) else 0) +
        2 * ∑ b, if f (e b).1 ≠ f (e b).2 then
          (if m j x b = 2 then 1 else 0) else 0 := by
      rw [sum_add_distrib,mul_sum]

/-- A binary parity rule for one corner gives a connected rule. -/
lemma ParityRule.rule
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    {k : Fin 3} {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {r : Ω → Pattern}
    {t : Ω → I → Pattern} {S : Ω → Finset B}
    (hr : ParityRule u e k μ r t S) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (r : Ω → Pattern)
      (t : Ω → I → Pattern) (m : Ω → B → ℕ), Rule u e k μ r t m := by
  have hb := (parity_repairs_iff (ends := lower e) (S := S) (p := μ)
    hr.all_connected hr.half).mp ⟨hr.nonneg,hr.total,hr.partition⟩
  rcases hb with ⟨_,_,J,hJ,z,m,hz,hz1,hm,hpar,hconn,hmean⟩
  letI : Fintype J := hJ
  refine ⟨J × Ω,inferInstance,fun y => z y.1 * μ y.2,
    fun y => r y.2,fun y => t y.2,fun y => m y.1 y.2,?_⟩
  refine {
    nonneg := fun y => mul_nonneg (hz y.1) (hr.nonneg y.2)
    root := product_projects hz1 hr.root
    outputs := ?_
    connected := fun y => hconn y.1 y.2
    even := ?_
    bound := ?_ }
  · intro i
    obtain ⟨w,hw,hc,hf,hx⟩ := hr.outputs i
    exact ⟨w,product_projects hz1 hw,hc,hf,hx⟩
  · intro y f
    obtain ⟨d,hd⟩ := crossing_multiplicity hm hpar y.1 y.2 f
    obtain ⟨a,ha⟩ := hr.even y.2 f
    refine ⟨a + d,?_⟩
    rw [hd] at *
    omega
  · intro b
    rw [Fintype.sum_prod_type]
    calc
      (∑ j, ∑ x, z j * μ x * (m j x b : ℝ)) =
          ∑ j, z j * ∑ x, μ x * (m j x b : ℝ) := by
        apply sum_congr rfl
        intro j _
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        ring
      _ ≤ 2 / 3 := hmean b

/-- Binary parity rules for all corners give a connector. -/
theorem connector_of_parity_rules
    (u : Fin 4 → I × Fin 4) (e : B → (I × Fin 4) × (I × Fin 4))
    (h : ∀ k, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (r : Ω → Pattern)
      (t : Ω → I → Pattern) (S : Ω → Finset B), ParityRule u e k μ r t S) :
    Connector u e := by
  intro k
  obtain ⟨Ω,hΩ,μ,r,t,S,hr⟩ := h k
  letI : Fintype Ω := hΩ
  exact hr.rule

#print axioms ParityRule.rule
#print axioms connector_of_parity_rules

end
end CutParityLaw
