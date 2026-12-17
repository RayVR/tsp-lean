import SpliceValue
import PartitionClosure
import SupportClosure

/-!
# Prices at a new root

The new root belongs to none of the sets. A path from a vertex to the
root then has length equal to the depth of the vertex.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]
variable {x : Option A → Option A → ℝ}

def rooted (M : Multiset (Finset A)) : Multiset (Finset (Option A)) :=
  M.map (Finset.map Function.Embedding.some)

omit [Fintype A] in
theorem length_symm (M : Multiset (Finset A)) (a b : A) :
    lengthSum M a b = lengthSum M b a := by
  simp only [lengthSum,across,ne_comm (a := decide (a ∈ _))]

omit [DecidableEq A] in
theorem rooted_proper {M : Multiset (Finset A)} (hm : ∀ S ∈ M, S.Nonempty) :
    ∀ S ∈ rooted M, S.Nonempty ∧ S ≠ univ := by
  intro S hs
  obtain ⟨T,ht,rfl⟩ := Multiset.mem_map.mp hs
  refine ⟨(hm T ht).map,fun e => ?_⟩
  have h : none ∈ T.map Function.Embedding.some := e.symm ▸ mem_univ _
  simp at h

omit [Fintype A] in
theorem root_length (M : Multiset (Finset A)) (a b : A) :
    lengthSum (rooted M) (some a) (some b) = lengthSum M a b := by
  simp [lengthSum,rooted,Multiset.map_map,Function.comp_def,across]

omit [Fintype A] in
theorem root_depth (M : Multiset (Finset A)) (a : A) :
    lengthSum (rooted M) (some a) none = depth M a := by
  simp [lengthSum,rooted,Multiset.map_map,Function.comp_def,across,depth]

theorem root_value (hx : SubtourFeasible x) (M : Multiset (Finset A))
    (hm : ∀ S ∈ M, S.Nonempty) (he : ∀ a b, Even (lengthSum M a b)) (H : A → ℕ) :
    (M.card : ℝ) ≤ objective (rounded (halfDist M) H) (fun a d => x (some a) (some d)) +
      ∑ a, ((depth M a : ℝ)/2) * x (some a) none := by
  let c (a b : Option A) := (lengthSum (rooted M) a b : ℝ) / 2
  have ht : objective c x = (1/2 : ℝ)*((rooted M).map fun S => cutWeight x S).sum := by
    simp only [c,div_eq_mul_inv,mul_comm _ (2:ℝ)⁻¹,one_mul,mul_one]
    rw [objective_mul,split_value hx]
  have h1 := split_floor hx (rooted M) (rooted_proper hm)
  have h2 : (rooted M).card = M.card := Multiset.card_map _ _
  rw [h2] at h1
  have hle : (M.card : ℝ) ≤ objective c x := by linarith
  rw [option_value hx c (fun a => by simp [c,length_symm _ none])] at hle
  simp only [c,root_depth,root_length] at hle
  refine hle.trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun d _ =>
    mul_le_mul_of_nonneg_right ?_ (hx.nonneg _ _)) (by norm_num)
  change (lengthSum M a d : ℝ) / 2 ≤ rounded (halfDist M) H a d
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  unfold rounded halfDist
  norm_cast
  have h := Nat.even_iff.mp (he a d)
  omega

theorem root_parity (hx : Feasible x) (hn : 3 ≤ Fintype.card (Option A))
    (M : Multiset (Finset A)) (hm : ∀ S ∈ M, S.Nonempty)
    (he : ∀ a b, Even (lengthSum M a b)) (ho : Odd M.card)
    (hp : ∀ a, Even (depth M a)) (H : A → ℕ) (t : ℕ) :
    (M.card : ℝ)+1 ≤ objective (rounded (halfDist M) H) (fun a d => x (some a) (some d)) +
      ∑ a, (((depth M a/2 + (depth M a/2 + H a + t)%2 : ℕ) : ℝ)) * x (some a) none := by
  let K : Option A → ℕ := fun a => a.elim t H
  have he' (a b : Option A) : Even (lengthSum (rooted M) a b) := by
    cases a with
    | none =>
      cases b with
      | none => simp [lengthSum,across]
      | some b => rw [length_symm,root_depth]; exact hp _
    | some a =>
      cases b with
      | none => rw [root_depth]; exact hp _
      | some b => rw [root_length]; exact he _ _
  have hcard : (rooted M).card = M.card := Multiset.card_map _ _
  have h := even_of_half hx hn (rooted M) K (rooted_proper hm) he' (hcard.symm ▸ ho)
  rw [option_value hx.1 _ (fun a => by
    simp only [rounded,halfDist,length_symm _ none]
    congr 2
    omega),hcard] at h
  unfold rounded halfDist
  simpa [rounded,halfDist,K,root_length,root_depth] using h

#print axioms root_value
#print axioms root_parity
end
end HalfCuts
