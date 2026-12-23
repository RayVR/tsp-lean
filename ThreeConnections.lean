import RootColorings
import RepairLaw

/-!
# The mean cost of a common repair

In a graph with three disjoint connections, use two connections as sets of
color changes. The third one corrects the parity of each change.
Each change divides the upper bound for the mean cost by two.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {a : E → V × V} {w : E → ℝ}
    {y : E → Bool} {S : Finset E}

omit [Fintype V] in
private theorem half_fee (y : E → Bool) (ha : Connected a univ)
    (hS : ∀ d ∈ S, w d = 0) (q : E → Bool) (hp : Parity g q)
    (hz : ∀ d ∈ star g none, q d = false)
    (X Y : (E → Bool) → Finset E)
    (h : ∀ x : E → Bool, Y x ⊆ X x ∧ Y x ⊆ X (fun d => x d ^^ q d) ∧
      Connected a (X x ∪ X (fun d => x d ^^ q d) ∪ S)) :
    2 * (∑ x : RootColors g y, fee a w (X x.val)) ≤
      ∑ x : RootColors g y, fee a w (Y x.val) := by
  have he := RootColors.sum_change (y := y) q hp hz (fun x => fee a w (X x))
  rw [two_mul]
  calc
    _ = ∑ x : RootColors g y, (fee a w (X x.val) + fee a w (X (fun e => x.val e ^^ q e))) := by
      rw [sum_add_distrib,he]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨h₁,h₂,hc⟩ := h x.val
      have h0 : fee a w (X x.val ∪ X (fun e => x.val e ^^ q e)) ≤ 0 :=
        (fee_le ha hc).trans_eq (sum_eq_zero hS)
      have hu := fee_union (w := w) ha (Y x.val) (X x.val) (X (fun e => x.val e ^^ q e)) h₁
      rw [union_eq_right.mpr h₂] at hu
      linarith only [hu,h0]

omit [Fintype V] in
theorem quarter_fee (y : E → Bool) (ha : Connected a univ)
    (hS : ∀ d ∈ S, w d = 0) (A B : Finset E)
    (hA : Connected a (S ∪ A)) (hB : Connected a (S ∪ B))
    (u v : E → Bool) (hu : Parity g u) (hv : Parity g v)
    (h0 : ∀ e ∈ star g none, u e = false) (h1 : ∀ e ∈ star g none, v e = false)
    (h₂ : ∀ e ∈ A, u e = true ∧ v e = false) (h₃ : ∀ e ∈ B, v e = true)
    (b : Bool) :
    4 * (∑ x : RootColors g y, fee a w (color x.val b)) ≤
      Fintype.card (RootColors g y) * fee a w ∅ := by
  let M (x : E → Bool) := A ∩ color x b
  have hm := half_fee y ha hS u hu h0 M (fun _ => ∅) (by
    intro x
    refine ⟨empty_subset _,empty_subset _,connected_mono hA ?_⟩
    intro e he
    rcases mem_union.mp he with h|h
    · exact mem_union_right _ h
    cases b <;> cases hx : x e <;> simp [M,h,(h₂ e h).1,color,hx]
  )
  have hc := half_fee y ha hS v hv h1 (fun x => color x b) M (by
    intro x
    refine ⟨inter_subset_right,?_,connected_mono hB ?_⟩
    · intro e he
      obtain ⟨h,l⟩ := mem_inter.mp he
      simpa [color,(h₂ e h).2] using l
    intro e he
    rcases mem_union.mp he with h|h
    · exact mem_union_right _ h
    cases b <;> cases hx : x e <;> simp [h₃ e h,color,hx]
  )
  rw [sum_const,card_univ,nsmul_eq_mul] at hm
  linarith only [hm,hc]

/-- Each partition that has no free edge between parts has three
edges between parts for each unit of rank, or more. -/
def TripleDensity (a : E → V × V) (S : Finset E) : Prop :=
  ∀ f : V → V, (∀ e ∈ S, f (a e).1 = f (a e).2) →
    3 * ((univ.image f).card - 1) ≤ (univ.filter fun d => f (a d).1 ≠ f (a d).2).card

/-- A lower bound on all partition sizes gives connections with bounded multiplicity. -/
theorem shared_connections [Nonempty V] {k b : ℕ} (ha : Connected a univ) (hk : 0 < k)
    (hs : ∀ f : V → V, (∀ e ∈ S, f (a e).1 = f (a e).2) →
      k * ((univ.image f).card - 1) ≤ b * (univ.filter fun e => f (a e).1 ≠ f (a e).2).card) :
    ∃ F : Fin k → Finset E, (∀ j, Connected a (S ∪ F j)) ∧ ∀ e, copies F e ≤ b := by
  apply (repair_counts_iff (g := fun _ : Fin k => a) (S := fun _ => S)
    (b := fun _ => b) (fun _ => ha)).mp
  · intro P l hl
    have he (j : Fin k) : k * ((univ.image (l j)).card - 1) ≤ b * P.card := by
      refine (hs (l j) (fun e he => hl j e (.inl he))).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro e he
      exact by_contra fun hh => (mem_filter.mp he).2 (hl j e (.inr hh))
    have ht := sum_le_sum (s := univ) fun i _ => he i
    rw [← Finset.mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at ht
    rw [sum_const,smul_eq_mul,mul_comm P.card]
    exact le_of_mul_le_mul_left ht hk

#print axioms shared_connections

theorem three_connections [Nonempty V] (ha : Connected a univ) (hs : TripleDensity a S) :
    ∃ F : Fin 3 → Finset E, (∀ j, Connected a (S ∪ F j)) ∧
      (∀ j, Disjoint (F j) S) ∧ ∀ d, copies F d ≤ 1 := by
  obtain ⟨F,hF,hc⟩ := shared_connections (S := S) (k := 3) (b := 1) ha (by decide)
    (fun f hf => by simpa only [one_mul] using hs f hf)
  refine ⟨fun j => F j \ S,fun j => ?_,fun _ => sdiff_disjoint,fun e => ?_⟩
  · exact connected_mono (hF j) (by intro e; simp)
  refine le_trans ?_ (hc e)
  exact sum_le_sum fun j _ => by by_cases he : e ∈ S <;> simp [he]

omit [Fintype V] [DecidableEq V] in
theorem shared_minimum {k b : ℕ} (ha : Connected a univ) (hw : ∀ e, 0 ≤ w e)
    (hS : ∀ e ∈ S, w e = 0) {F : Fin k → Finset E}
    (hc : ∀ j, Connected a (S ∪ F j)) (hd : ∀ d, copies F d ≤ b) :
    k * fee a w ∅ ≤ b * ∑ d, w d := by
  have h (j : Fin k) : fee a w ∅ ≤ ∑ e ∈ F j, w e := by
    have hu := fee_le (w := w) ha (X := ∅) (F := S ∪ F j)
      (by rw [empty_union]; exact hc j)
    have hx := sum_union_inter (s₁ := S) (s₂ := F j) (f := w)
    rw [sum_eq_zero hS,zero_add] at hx
    exact hu.trans ((le_add_of_nonneg_right
      (sum_nonneg fun d _ => hw d)).trans_eq hx)
  calc
    _ = ∑ _ : Fin k, fee a w ∅ := by simp
    _ ≤ ∑ j, ∑ e ∈ F j, w e := sum_le_sum fun j _ => h j
    _ = ∑ e, (copies F e : ℝ) * w e := by
      simp only [copies,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,
        ite_mul,one_mul,zero_mul]
      rw [sum_comm]
      simp
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hd d) (hw d)

theorem uniform_fee (hg : Quartic g) (o : V) (y : E → Bool)
    (hw : ∀ e, 0 ≤ w e) (hS : ∀ d ∈ S, w d = 0) (hr : star g none ⊆ S)
    (hs : TripleDensity (interior g o) S) :
    3 * fee (interior g o) w ∅ ≤ ∑ d, w d ∧
    ∀ b, 4 * (∑ x : RootColors g y, fee (interior g o) w (color x.val b)) ≤
      Fintype.card (RootColors g y) * fee (interior g o) w ∅ := by
  letI : Nonempty V := ⟨o⟩
  have ha := interior_connected hg o
  obtain ⟨F,hF,hd,hc⟩ := three_connections ha hs
  refine ⟨by simpa using shared_minimum ha hw hS hF hc,?_⟩
  have hp : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hij
    rw [disjoint_left]
    intro e hi hj
    have hk := hc e
    have hsub : ({i,j} : Finset (Fin 3)) ⊆ univ := subset_univ _
    have hh := sum_le_sum_of_subset hsub (f := fun k => if e ∈ F k then 1 else (0:ℕ))
    rw [sum_pair hij,if_pos hi,if_pos hj] at hh
    exact absurd (hh.trans hk) (by decide)
  let T := (S ∪ F 2) \ star g none
  have ht : Connected (interior g o) T := by
    intro f hf
    apply hF 2 f
    intro d hd
    by_cases h : d ∈ star g none
    · rcases he : g d with ⟨_|a,_|b⟩ <;> simp [star,he,interior] at h ⊢
    exact hf d (mem_sdiff.mpr ⟨hd,h⟩)
  have hf (j : Fin 3) (h : j ≠ 2) :
      ∃ t, Parity g t ∧ (∀ d ∈ star g none, t d = false) ∧
        (∀ d ∈ F j, t d = true) ∧ ∀ i, i ≠ 2 → i ≠ j → ∀ d ∈ F i, t d = false := by
    have hh := (hd j).mono_right hr
    have hr' := (disjoint_union_right.mpr ⟨hd j,hp j 2 h⟩).mono_right
      (show T ⊆ S ∪ F 2 from sdiff_subset)
    obtain ⟨X,hx,hX,hp'⟩ := root_correction o ht hr'
      (by rw [disjoint_iff_inter_eq_empty.mp hh]; simp)
    refine ⟨_,hp',fun d h' => ?_,fun d h' => decide_eq_true (hx h'),?_⟩
    · apply decide_eq_false
      intro hX'
      exact (mem_union.mp (hX hX')).elim (fun he => disjoint_left.mp hh he h')
        (fun he => (mem_sdiff.mp he).2 h')
    intro i hi hij d h'
    apply decide_eq_false
    intro he
    rcases mem_union.mp (hX he) with hj|ht'
    · exact disjoint_left.mp (hp i _ hij) h' hj
    exact disjoint_left.mp (disjoint_union_right.mpr ⟨hd i,hp _ _ hi⟩)
      h' (mem_sdiff.mp ht').1
  obtain ⟨u,hu,h0,hA,_⟩ := hf 0 (by decide)
  obtain ⟨v,hv,h1,hB,hz⟩ := hf 1 (by decide)
  exact quarter_fee y ha hS _ _ (hF 0) (hF 1) _ _ hu hv h0 h1
    (fun d h => ⟨hA d h,hz 0 (by decide) (by decide) d h⟩) hB

#print axioms uniform_fee

end
end RailBridge.Paired
