import DirectedNetwork
import BlockVariation
import CircleVariation

/-!
# Cut Variation in Directed Networks

These results use the boundary capacity and the capacity of each child.
-/

namespace DirectedGap

open Finset

/-- A network has the specified bounds for terminal and internal cuts. -/
def Vary {V E : Type} [Fintype E] (g : E → Ends V × Ends V) (w : E → ℕ)
    (T m : ℕ) : Prop :=
  ∀ x : Ends V → Bool,
    (x (.inl false) ≠ x (.inl true) → m ≤ variation g w x) ∧
    (x (.inl false) = x (.inl true) →
      (∃ u v, x u ≠ x v) → 2 * T ≤ variation g w x)

private theorem variation_rows {V : Type} [Fintype V] {r : ℕ}
    (pin : Fin r → Bool → V) (w : Step r → ℕ) (x : Ends V → Bool) :
    variation (rows pin) w x =
      travel (fun j ↦ w (false, j)) (x (.inl false)) (x (.inl true))
        (fun i ↦ x (.inr (pin i false))) +
      travel (fun j ↦ w (true, j)) (x (.inl false)) (x (.inl true))
        (fun i ↦ x (.inr (pin i true))) := by
  have hpath (b : Bool) (j : Fin (r + 1)) :
      x (Fin.cons (α := fun _ ↦ Ends V) (Sum.inl false : Ends V)
          (fun i : Fin r ↦ (Sum.inr (pin i b) : Ends V)) j) ≠
          x (Fin.snoc (α := fun _ ↦ Ends V)
            (fun i : Fin r ↦ (Sum.inr (pin i b) : Ends V))
            (Sum.inl true : Ends V) j) ↔
        Fin.cons (α := fun _ ↦ Bool) (x (Sum.inl false : Ends V))
            (fun i : Fin r ↦ x (Sum.inr (pin i b) : Ends V)) j ≠
          Fin.snoc (α := fun _ ↦ Bool)
            (fun i : Fin r ↦ x (Sum.inr (pin i b) : Ends V))
            (x (Sum.inl true : Ends V)) j := by
    have hc := congrFun
      (Fin.comp_cons x (Sum.inl false) (fun i ↦ Sum.inr (pin i b))) j
    have hs := congrFun
      (Fin.comp_snoc x (fun i ↦ Sum.inr (pin i b)) (Sum.inl true)) j
    exact Iff.of_eq (by
      simpa only [Function.comp_apply] using congrArg₂ (fun a b ↦ a ≠ b) hc hs)
  unfold variation travel
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1 <;> apply sum_congr rfl <;> intro j _
  · simp only [rows, orient, Bool.false_eq_true, ↓reduceIte]
    rw [if_congr (hpath false j) rfl rfl]
  · simp only [rows, orient, Bool.true_eq_false, ↓reduceIte]
    rw [if_congr (by simpa only [ne_comm] using hpath true j) rfl rfl]

private theorem variation_block {V E : Type} [Fintype E] [Fintype V] {r : ℕ}
    (g : E → Ends V × Ends V) (w : Bundle r E → ℕ)
    (x : Ends (Children r V) → Bool) :
    variation (block g) w x =
      travel (fun j ↦ w (.inl (false, j))) (x (.inl false)) (x (.inl true))
          (fun i ↦ x (.inr (i, .inl false))) +
        travel (fun j ↦ w (.inl (true, j))) (x (.inl false)) (x (.inl true))
          (fun i ↦ x (.inr (i, .inl true))) +
        ∑ i : Fin r, variation g (fun e ↦ w (.inr (i, e)))
          (fun u ↦ x (.inr (i, u))) := by
  unfold variation
  rw [Fintype.sum_sum_type]
  change
    variation (rows (fun i b ↦ (i, .inl b))) (fun e ↦ w (.inl e)) x +
      (∑ e : Fin r × E,
        if x (.inr (e.1, (g e.2).1)) ≠ x (.inr (e.1, (g e.2).2))
        then w (.inr e) else 0) = _
  rw [variation_rows]
  rw [Fintype.sum_prod_type]

private theorem variation_ring {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} [NeZero r] (g : E → Ends V × Ends V) (w : TopBundle r E → ℕ)
    (x : Children r V → Bool) :
    variation (ring g) w x =
      circle (fun i ↦ w (.inl (true, i))) (fun i ↦ x (i, .inl true)) +
        circle (fun i ↦ w (.inl (false, i))) (fun i ↦ x (i, .inl false)) +
        ∑ i : Fin r, variation g (fun e ↦ w (.inr (i, e)))
          (fun u ↦ x (i, u)) := by
  unfold variation
  rw [Fintype.sum_sum_type]
  change
    (∑ e : Bool × Fin r,
      if x ((ring g (.inl e)).1) ≠ x ((ring g (.inl e)).2) then w (.inl e) else 0) +
      (∑ e : Fin r × E,
        if x ((ring g (.inr e)).1) ≠ x ((ring g (.inr e)).2) then w (.inr e) else 0) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  unfold circle
  congr 1
  · congr 1
    · apply sum_congr rfl
      intro i _
      simp [ring, orient, ne_comm]
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rfl

/-- The two rows give the terminal and internal cut bounds. -/
theorem vary_rows {r T m : ℕ} (w : Step r → ℕ) (lo pair : Bool → ℕ)
    (hlo : ∀ b j, lo b ≤ w (b, j))
    (hpair : ∀ b j k, j ≠ k → pair b ≤ w (b, j) + w (b, k))
    (hm : m ≤ lo false + lo true) (hT : 2 * T ≤ pair false + pair true) :
    Vary (rows (fun i _ ↦ i)) w T m := by
  intro x
  constructor
  · intro hends
    rw [variation_rows]
    have hfalse := le_travel_of_endpoints_ne (fun j ↦ w (false, j))
      (x (.inl false)) (x (.inl true)) (fun i ↦ x (.inr i)) hends (hlo false)
    have htrue := le_travel_of_endpoints_ne (fun j ↦ w (true, j))
      (x (.inl false)) (x (.inl true)) (fun i ↦ x (.inr i)) hends (hlo true)
    omega
  · intro hends hnonconst
    rw [variation_rows]
    have hinter : ∃ i : Fin r, x (.inr i) ≠ x (.inl false) := by
      by_contra hn
      push_neg at hn
      obtain ⟨u, v, huv⟩ := hnonconst
      have hall (z : Ends (Fin r)) : x z = x (.inl false) := by
        cases z with
        | inl b => cases b <;> simp [hends]
        | inr i => exact hn i
      exact huv ((hall u).trans (hall v).symm)
    have hfalse := le_travel_of_internal_ne (fun j ↦ w (false, j))
      (x (.inl false)) (fun i ↦ x (.inr i)) hinter (hpair false)
    have htrue := le_travel_of_internal_ne (fun j ↦ w (true, j))
      (x (.inl false)) (fun i ↦ x (.inr i)) hinter (hpair true)
    calc
      2 * T ≤ pair false + pair true := hT
      _ ≤
          travel (fun j ↦ w (false, j)) (x (.inl false)) (x (.inl false))
              (fun i ↦ x (.inr i)) +
            travel (fun j ↦ w (true, j)) (x (.inl false)) (x (.inl false))
              (fun i ↦ x (.inr i)) := Nat.add_le_add hfalse htrue
      _ = _ := by rw [hends]

/-- A block uses the cut bounds from its rows and children. -/
theorem vary_block {V E : Type} [Fintype E] [Fintype V] {r T m : ℕ}
    (g : E → Ends V × Ends V) (w : Bundle r E → ℕ)
    (lo pair : Bool → ℕ) (M : Fin r → ℕ)
    (hchild : ∀ i, Vary g (fun e ↦ w (.inr (i, e))) T (M i))
    (hlo : ∀ b j, lo b ≤ w (.inl (b, j)))
    (hpair : ∀ b j k, j ≠ k →
      pair b ≤ w (.inl (b, j)) + w (.inl (b, k)))
    (hm : m ≤ lo false + lo true) (hT : 2 * T ≤ pair false + pair true)
    (hleft : ∀ i, T ≤ w (.inl (false, i.castSucc)) + M i)
    (hright : ∀ i, T ≤ w (.inl (false, i.succ)) + M i)
    (hboth : ∀ i, 2 * T ≤
      w (.inl (false, i.castSucc)) + w (.inl (false, i.succ)) + M i)
    (hleft' : ∀ i, T ≤ w (.inl (true, i.castSucc)) + M i)
    (hright' : ∀ i, T ≤ w (.inl (true, i.succ)) + M i)
    (hboth' : ∀ i, 2 * T ≤
      w (.inl (true, i.castSucc)) + w (.inl (true, i.succ)) + M i) :
    Vary (block g) w T m := by
  classical
  intro x
  constructor
  · intro hends
    rw [variation_block]
    have hfalse := le_travel_of_endpoints_ne (fun j ↦ w (.inl (false, j)))
      (x (.inl false)) (x (.inl true)) (fun i ↦ x (.inr (i, .inl false)))
      hends (hlo false)
    have htrue := le_travel_of_endpoints_ne (fun j ↦ w (.inl (true, j)))
      (x (.inl false)) (x (.inl true)) (fun i ↦ x (.inr (i, .inl true)))
      hends (hlo true)
    omega
  · intro hends hnonconst
    rw [variation_block, ← hends]
    let s := x (.inl false)
    let xf : Fin r → Bool := fun i ↦ x (.inr (i, .inl false))
    let xt : Fin r → Bool := fun i ↦ x (.inr (i, .inl true))
    let vi : Fin r → ℕ := fun i ↦
      variation g (fun e ↦ w (.inr (i, e))) (fun u ↦ x (.inr (i, u)))
    by_cases hf : ∃ i, xf i ≠ s
    · by_cases ht : ∃ i, xt i ≠ s
      · have hfalse := le_travel_of_internal_ne
          (fun j ↦ w (.inl (false, j))) s xf hf (hpair false)
        have htrue := le_travel_of_internal_ne
          (fun j ↦ w (.inl (true, j))) s xt ht (hpair true)
        dsimp only [s, xf, xt, vi] at hfalse htrue ⊢
        omega
      · push_neg at ht
        have htravel := two_mul_le_travel_add (fun j ↦ w (.inl (false, j)))
          M s xf hleft hright hboth hf
        have hsum : (∑ i, if xf i ≠ s then M i else 0) ≤ ∑ i, vi i := by
          apply sum_le_sum
          intro i _
          by_cases hi : xf i ≠ s
          · rw [if_pos hi]
            have hc := (hchild i (fun u ↦ x (.inr (i, u)))).1
            apply hc
            dsimp only [xf, xt, s] at hi ht
            exact fun h ↦ hi (h.trans (ht i))
          · simp [hi, vi]
        dsimp only [s, xf, xt, vi] at htravel hsum ⊢
        omega
    · push_neg at hf
      by_cases ht : ∃ i, xt i ≠ s
      · have htravel := two_mul_le_travel_add (fun j ↦ w (.inl (true, j)))
          M s xt hleft' hright' hboth' ht
        have hsum : (∑ i, if xt i ≠ s then M i else 0) ≤ ∑ i, vi i := by
          apply sum_le_sum
          intro i _
          by_cases hi : xt i ≠ s
          · rw [if_pos hi]
            have hc := (hchild i (fun u ↦ x (.inr (i, u)))).1
            apply hc
            dsimp only [xf, xt, s] at hi hf
            exact fun h ↦ hi (h.symm.trans (hf i))
          · simp [hi, vi]
        dsimp only [s, xf, xt, vi] at htravel hsum ⊢
        omega
      · push_neg at ht
        have hinter : ∃ i : Fin r, ∃ u : Ends V, x (.inr (i, u)) ≠ s := by
          by_cases hz : ∃ i : Fin r, ∃ u : Ends V, x (.inr (i, u)) ≠ s
          · exact hz
          · exfalso
            push_neg at hz
            obtain ⟨u, v, huv⟩ := hnonconst
            have hall (z : Ends (Children r V)) : x z = s := by
              cases z with
              | inl b => cases b <;> simp [s, hends]
              | inr p => exact hz p.1 p.2
            exact huv ((hall u).trans (hall v).symm)
        obtain ⟨i, u, hu⟩ := hinter
        have hc := (hchild i (fun z ↦ x (.inr (i, z)))).2
        have hci : 2 * T ≤ vi i := by
          apply hc
          · dsimp only [xf, xt, s] at hf ht
            exact (hf i).trans (ht i).symm
          · exact ⟨u, .inl false, fun h ↦ hu (h.trans (hf i))⟩
        have hmem : vi i ≤ ∑ j, vi j := by
          exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        dsimp only [s, xf, xt, vi] at hci hmem ⊢
        omega

/-- A ring gives the internal cut bound without terminal conditions. -/
theorem vary_ring {V E : Type} [Fintype E] [Fintype V]
    {r T : ℕ} [NeZero r] (hr : 6 ≤ r)
    (g : E → Ends V × Ends V) (w : TopBundle r E → ℕ)
    (pair : Bool → ℕ) (M : Fin r → ℕ)
    (hchild : ∀ i, Vary g (fun e ↦ w (.inr (i, e))) T (M i))
    (hM : ∀ i, 2 ≤ M i) (hT : T ≤ 6)
    (hpair : ∀ b i j, i ≠ j → pair b ≤ w (.inl (b, i)) + w (.inl (b, j)))
    (hpairs : 2 * T ≤ pair false + pair true)
    (hleft : ∀ b i, T ≤ w (.inl (b, i - 1)) + M i)
    (hright : ∀ b i, T ≤ w (.inl (b, i)) + M i)
    (hboth : ∀ b i, 2 * T ≤ w (.inl (b, i - 1)) + w (.inl (b, i)) + M i) :
    ∀ x : Children r V → Bool, (∃ u v, x u ≠ x v) →
      2 * T ≤ variation (ring g) w x := by
  classical
  intro x hnonconst
  rw [variation_ring]
  let xf : Fin r → Bool := fun i ↦ x (i, .inl false)
  let xt : Fin r → Bool := fun i ↦ x (i, .inl true)
  let vi : Fin r → ℕ := fun i ↦
    variation g (fun e ↦ w (.inr (i, e))) (fun u ↦ x (i, u))
  by_cases hf : ∃ i j, xf i ≠ xf j
  · by_cases ht : ∃ i j, xt i ≠ xt j
    · have hfalse := pair_le_circle hr (fun i ↦ w (.inl (false, i))) xf
        (pair false) hf (hpair false)
      have htrue := pair_le_circle hr (fun i ↦ w (.inl (true, i))) xt
        (pair true) ht (hpair true)
      dsimp only [xf, xt, vi] at hfalse htrue ⊢
      omega
    · push_neg at ht
      let s := xt 0
      have hne : ∃ i, xf i ≠ s := by
        by_contra hn
        push_neg at hn
        obtain ⟨i, j, hij⟩ := hf
        exact hij ((hn i).trans (hn j).symm)
      have htravel := two_mul_le_circle_add hr (fun i ↦ w (.inl (false, i)))
        M xf T hM hT (hleft false) (hright false) (hboth false) s hne
      have hsum : (∑ i, if xf i ≠ s then M i else 0) ≤ ∑ i, vi i := by
        apply sum_le_sum
        intro i _
        by_cases hi : xf i ≠ s
        · rw [if_pos hi]
          apply (hchild i (fun u ↦ x (i, u))).1
          dsimp only [xf, xt, s] at hi ht
          exact fun h ↦ hi (h.trans (ht i 0))
        · simp [hi, vi]
      dsimp only [xf, xt, vi] at htravel hsum ⊢
      omega
  · push_neg at hf
    by_cases ht : ∃ i j, xt i ≠ xt j
    · let s := xf 0
      have hne : ∃ i, xt i ≠ s := by
        by_contra hn
        push_neg at hn
        obtain ⟨i, j, hij⟩ := ht
        exact hij ((hn i).trans (hn j).symm)
      have htravel := two_mul_le_circle_add hr (fun i ↦ w (.inl (true, i)))
        M xt T hM hT (hleft true) (hright true) (hboth true) s hne
      have hsum : (∑ i, if xt i ≠ s then M i else 0) ≤ ∑ i, vi i := by
        apply sum_le_sum
        intro i _
        by_cases hi : xt i ≠ s
        · rw [if_pos hi]
          apply (hchild i (fun u ↦ x (i, u))).1
          dsimp only [xf, xt, s] at hi hf
          exact fun h ↦ hi (h.symm.trans (hf i 0))
        · simp [hi, vi]
      dsimp only [xf, xt, vi] at htravel hsum ⊢
      omega
    · push_neg at ht
      by_cases hs : xf 0 = xt 0
      · have hinter : ∃ i : Fin r, ∃ u : Ends V, x (i, u) ≠ xf 0 := by
          by_cases hz : ∃ i : Fin r, ∃ u : Ends V, x (i, u) ≠ xf 0
          · exact hz
          · exfalso
            push_neg at hz
            obtain ⟨u, v, huv⟩ := hnonconst
            exact huv ((hz u.1 u.2).trans (hz v.1 v.2).symm)
        obtain ⟨i, u, hu⟩ := hinter
        have hci : 2 * T ≤ vi i := by
          apply (hchild i (fun z ↦ x (i, z))).2
          · dsimp only [xf, xt] at hf ht hs
            exact (hf i 0).trans (hs.trans (ht 0 i))
          · refine ⟨u, .inl false, ?_⟩
            dsimp only [xf] at hu hf
            exact fun h ↦ hu (h.trans (hf i 0))
        have hmem : vi i ≤ ∑ j, vi j :=
          single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        dsimp only [xf, xt, vi] at hci hmem ⊢
        omega
      · have hsum : (∑ i, M i) ≤ ∑ i, vi i := by
          apply sum_le_sum
          intro i _
          apply (hchild i (fun u ↦ x (i, u))).1
          dsimp only [xf, xt] at hf ht hs
          exact fun h ↦ hs ((hf 0 i).trans (h.trans (ht i 0)))
        have hmass : 2 * r ≤ ∑ i, M i := by
          simpa only [card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul,
            Nat.mul_comm] using
            sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ ↦ hM i)
        dsimp only [xf, xt, vi] at hsum ⊢
        omega

#print axioms Vary
#print axioms vary_rows
#print axioms vary_block
#print axioms vary_ring

end DirectedGap
