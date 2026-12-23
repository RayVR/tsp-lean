import CutExchange
import EulerBasis

/-!
# Spanning trees with simultaneous cut bounds

Reserve two distinct edges in a quartic graph.
Each partition of the rest into two trees has the same probability.
Round the number of tree edges on each cut up to an even number.
The mean is at most two thirds of the initial cut size.
-/

namespace RailBridge.DoubleTree
open Finset
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : E → V × V} {T U : Finset E} {i j : E}
open Paired
variable [Fintype E]

/-- After reservation of two copies the graph is a union of two spanning trees. -/
theorem pairs_exist (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hij : i ≠ j) :
    let D := (univ : Finset E) \ {i,j}
    (pairs (fun e : ↥D => g e.val)).Nonempty := by
  intro D
  let a := fun e : ↥D => g e.val
  have hd : Fintype.card ↥D = 2 * (Fintype.card V - 1) := by
    rw [Fintype.card_coe,show D = univ \ {i,j} from rfl,
      card_sdiff (subset_univ _),card_pair hij,card_univ,Turns.four_count hg hl]
    omega
  obtain ⟨W,hW,hdisj,hs,ht⟩ := reserved_trees hg.cuts hij
  let T := univ.filter (fun e : ↥D => e.val ∈ W false)
  have hm (z : Bool) (e : E) (he : e ∈ W z) : e ∈ D := by
    have hn : e ≠ i := by rintro rfl; exact hs _ he
    have hm : e ≠ j := by rintro rfl; exact ht _ he
    simp [D,hn,hm]
  have hT : Connected a T := by
    intro f hf
    exact hW false f (fun e he => hf ⟨e,hm _ _ he⟩ (mem_filter.mpr ⟨mem_univ _,he⟩))
  have hU : Connected a Tᶜ := by
    intro f hf
    refine hW true f (fun e he => hf ⟨e,hm _ _ he⟩ (mem_compl.mpr ?_))
    exact fun h => disjoint_left.mp hdisj (mem_filter.mp h).2 he
  have hcard : T.card + Tᶜ.card = Fintype.card ↥D := by
    rw [add_comm,card_compl_add_card]
  have ha := rank_le hT
  have hb := rank_le hU
  exact ⟨T,mem_pairs.mpr ⟨⟨hT,by omega⟩,⟨hU,by omega⟩⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem cut_size (g : E → V × V) (f : V → Bool) :
    (univ.filter fun e => f (g e).1 ≠ f (g e).2).card = boundary g f := by
  rw [card_filter,boundary]
  exact sum_congr rfl fun _ _ => by simp [jump]

/-- A reserved edge that crosses the cut gives a saving. -/
theorem reserved_bound (hg : Quartic g) (hij : i ≠ j) (f : V → Bool) :
    let D := (univ : Finset E) \ {i,j}
    let a := fun e : ↥D => g e.val
    let b := fun e => jump (f (g e).1) (f (g e).2)
    3 * (∑ T : ↥(pairs a), rounded (boundary (fun e : ↥T.val => a e.val) f)) +
      (b i + b j) * (pairs a).card ≤ 2 * boundary g f * (pairs a).card := by
  intro D a b
  let C := univ.filter fun e => f (a e).1 ≠ f (a e).2
  have hC : Cut a f C := by
    intro e
    simp only [C,mem_filter,mem_univ,true_and,ne_eq,sign_zero]
  have he (T : Finset ↥D) : boundary (fun e : ↥T => a e.val) f = (T ∩ C).card := by
    have hf : T ∩ C = T.filter (fun e => f (a e).1 ≠ f (a e).2) := by
      ext e
      simp [C]
    rw [boundary,sum_coe_sort T (fun e => b e.val),hf,card_filter]
    exact sum_congr rfl fun _ _ => by simp [a,b,jump]
  have hh : C.card + (b i + b j) = boundary g f := by
    change (univ.filter fun e => f (a e).1 ≠ f (a e).2).card + _ = _
    rw [cut_size,boundary,sum_coe_sort D b,← sum_pair (f := b) hij]
    exact sum_sdiff (f := b) (subset_univ _)
  simp_rw [he]
  rw [sum_coe_sort (pairs a) (fun T => rounded (T ∩ C).card)]
  by_cases hn : PathSubtour.Nonconstant f
  · have hk := hg.cuts f hn
    have hb (e) : b e ≤ 1 := by unfold b jump; split <;> decide
    have hp := hb i
    have hq := hb j
    have h : 2 * max 3 C.card + (b i + b j) ≤ 2 * boundary g f := by omega
    refine (Nat.add_le_add_right (rounded_mean hC) _).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ h
  have hz : C = ∅ := by
    by_contra h
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr h
    exact hn ⟨_,_,(mem_filter.mp he).2⟩
  simp only [hz,inter_empty,card_empty,rounded,Nat.zero_mod,add_zero,sum_const_zero,
    mul_zero,zero_add]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms pairs_exist
#print axioms reserved_bound

open FractionalCuts

/-- One law on spanning trees of the support works for all cuts at once.
Only the rounded counts are bounded. A common parity correction is a separate question. -/
theorem half_rounded [Nontrivial V] {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (K : I → Type) (_ : ∀ i, Fintype (K i))
      (a : ∀ i, K i → V × V),
      (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i j, 0 < x (a i j).1 (a i j).2) ∧ (∀ i, Tree (a i) univ) ∧
      ∀ S : Finset V, 3 * (Fintype.card V : ℝ) *
        (∑ i, p i * rounded (boundary (a i) (fun v => decide (v ∈ S)))) ≤
        (4 * (Fintype.card V : ℝ) - 2) * cutWeight x S := by
  obtain ⟨B,_,G,hq,hl,rfl⟩ := half_quartic hx hh
  let σ : V × Bool ≃ B := Fintype.equivOfCardEq
    (by rw [Turns.four_count hq hl,Fintype.card_prod,Fintype.card_bool,mul_comm])
  have hij (v : V) : σ (v,true) ≠ σ (v,false) := fun h => by
    have := σ.injective h
    simp at this
  let D (v : V) := (univ : Finset B) \ {σ (v,true),σ (v,false)}
  let b (v) (e : ↥(D v)) := G e.val
  let A (v) := pairs (b v)
  let I := Σ v, ↥(A v)
  let n : ℝ := Fintype.card V
  let k (v) : ℝ := (A v).card
  have hn : 0 < n := by unfold n; positivity
  have hk (v) : 0 < k v := Nat.cast_pos.mpr (card_pos.mpr (pairs_exist hq hl (hij v)))
  let K (i : I) := ↥i.2.val
  let a (i : I) (j : K i) := b i.1 j.val
  refine ⟨I,inferInstance,fun i => (n * k i.1)⁻¹,K,fun i => inferInstance,a,
    fun i => inv_pos.mpr (mul_pos hn (hk i.1)),?_,?_,?_,?_⟩
  · rw [Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    change (∑ v, k v * (n * k v)⁻¹) = 1
    have he (v) : k v * (n * k v)⁻¹ = n⁻¹ := by
      rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (hk v).ne',one_mul]
    simp only [he,sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  · intro i j
    unfold graphPoint
    apply mul_pos (by norm_num)
    let e := j.val.val
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun d =>
      edgeInd (G d).1 (G d).2 (a i j).1 (a i j).2)
      (fun _ _ => by dsimp only [edgeInd]; split_ifs <;> norm_num) (mem_univ e))
    change 0 < edgeInd (G e).1 (G e).2 (G e).1 (G e).2
    simp [edgeInd,hl]
  · intro i
    have h : Tree (b i.1) i.2.val := (mem_pairs.mp i.2.property).1
    refine ⟨?_,by simpa [K] using h.2⟩
    intro f hf
    exact h.1 f fun e he => hf ⟨e,he⟩ (mem_univ _)
  intro S
  let f (v) := decide (v ∈ S)
  let c (e) := jump (f (G e).1) (f (G e).2)
  let R (i : I) : ℝ := rounded (boundary (a i) f)
  have hr (v : V) : 3 * n * (∑ t : ↥(A v), (n * k v)⁻¹ * R ⟨v,t⟩) +
      ((c (σ (v,true)) + c (σ (v,false)) : ℕ) : ℝ) ≤ 2 * boundary G f := by
    have ht : 3 * (∑ t : ↥(A v), R ⟨v,t⟩) +
        ((c (σ (v,true)) + c (σ (v,false)) : ℕ) : ℝ) * k v ≤ 2 * boundary G f * k v := by
      unfold R k
      exact_mod_cast reserved_bound hq (hij v) f
    rw [← mul_sum]
    apply (mul_le_mul_iff_of_pos_right (hk v)).mp
    rw [add_mul]
    have hcancel (z : ℝ) : 3 * n * ((n * k v)⁻¹ * z) * k v = 3 * z := by
      calc
        _ = (n * k v) * (n * k v)⁻¹ * (3 * z) := by ring
        _ = 3 * z := by rw [mul_inv_cancel₀ (mul_pos hn (hk v)).ne',one_mul]
    rw [hcancel]
    exact ht
  have hsum := sum_le_sum (fun v (_ : v ∈ univ) => hr v)
  have hc : (∑ v, ((c (σ (v,true)) + c (σ (v,false)) : ℕ) : ℝ)) = boundary G f := by
    rw [← Nat.cast_sum]
    congr 1
    change (∑ v, (c (σ (v,true)) + c (σ (v,false)))) = ∑ e, c e
    rw [← Equiv.sum_comp σ c,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
  rw [sum_add_distrib,← mul_sum,hc,sum_const,card_univ,nsmul_eq_mul] at hsum
  rw [Fintype.sum_sigma,graphPoint_cut]
  change 3 * n * (∑ v, ∑ t : ↥(A v), (n * k v)⁻¹ * R ⟨v,t⟩) ≤
    (4 * n - 2) * (2 / ((4 : ℕ) : ℝ) * boundary G f)
  rw [Nat.cast_ofNat]
  change _ + (boundary G f : ℝ) ≤ n * (2 * (boundary G f : ℝ)) at hsum
  linarith only [hsum]

#print axioms half_rounded

end
end RailBridge.DoubleTree
