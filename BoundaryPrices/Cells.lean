import BoundaryPrices.TerminalCuts

/-!
# Two different splits divide the shore into four nonempty parts

Each edge between the parts pays for two of their boundaries.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

variable {cap : E → ℝ} {D : Finset E} {α : ℝ}

omit [Fintype V] in
private theorem label_cost (l : V → Bool × Bool)
    (hfull : ∀ a, ∃ v ∈ S, l v = a)
    (hcross : ∀ e ∈ inside g S, l (g e).1 ≠ l (g e).2 → e ∈ D)
    (hcap : ∀ e, 0 ≤ cap e)
    (hmin : ∀ W ⊆ S, W.Nonempty → (S \ W).Nonempty →
      α ≤ ∑ e ∈ across g S W, cap e) :
    2 * α ≤ ∑ e ∈ D, cap e := by
  let W (a) := S.filter fun v => l v = a
  have lower (a : Bool × Bool) : α ≤ ∑ e ∈ across g S (W a), cap e := by
    obtain ⟨v,hv,hv'⟩ := hfull a
    obtain ⟨w,hw,hw'⟩ := hfull (!a.1,a.2)
    have hn : (!a.1,a.2) ≠ a := fun h => by
      have ht : (!a.1) = a.1 := congrArg Prod.fst h
      cases x : a.1 <;> simp [x] at ht
    exact hmin _ (filter_subset _ _) ⟨v,mem_filter.mpr ⟨hv,hv'⟩⟩
      ⟨w,mem_sdiff.mpr ⟨hw,fun h => hn (hw'.symm.trans (mem_filter.mp h).2)⟩⟩
  have upper (e : E) :
      (∑ a, if e ∈ across g S (W a) then cap e else 0) ≤
        if e ∈ D then 2 * cap e else 0 := by
    have ends (a) (ha : e ∈ across g S (W a)) :
        e ∈ D ∧ (l (g e).1 = a ∨ l (g e).2 = a) := by
      have hi : e ∈ inside g S := (mem_inter.mp ha).1
      obtain ⟨h1,h2,hn⟩ := mem_across.mp ha
      simp only [W,mem_filter,h1,h2,true_and] at hn
      exact ⟨hcross e hi (fun he => hn (by rw [he])),by tauto⟩
    by_cases he : e ∈ D
    · rw [if_pos he]
      let f (v : V) (a : Bool × Bool) := if l v = a then cap e else 0
      have heq : 2 * cap e = ∑ a, (f (g e).1 a + f (g e).2 a) := by
        rw [sum_add_distrib]
        simp [f,two_mul]
      rw [heq]
      refine sum_le_sum fun a _ => ?_
      unfold f
      by_cases ha : e ∈ across g S (W a)
      · rcases (ends a ha).2 with hb|hc
        · rw [if_pos ha,if_pos hb]
          split <;> linarith only [hcap e]
        rw [if_pos ha,if_pos hc]
        split <;> linarith only [hcap e]
      rw [if_neg ha]
      split_ifs <;> linarith only [hcap e]
    rw [if_neg he]
    exact le_of_eq (sum_eq_zero fun a _ => if_neg fun h => he (ends a h).1)
  have h1 := sum_le_sum (s := univ) fun a _ => lower a
  have h2 := sum_le_sum (s := univ) fun e _ => upper e
  rw [sum_comm] at h2
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum] at h2
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_bool] at h1
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at h1
  linarith only [h1,h2]

omit [Fintype V] in
theorem four_cells {B C : Finset V} (ha : A ⊆ border g S) (h4 : A.card = 4) (ho : o ∈ A)
    {k t : ↥((A.erase o).powersetCard 2)} (hne : k ≠ t)
    (hb : B ⊆ S) (hc : C ⊆ S) (hk : A ∩ border g B = k.val) (ht : A ∩ border g C = t.val)
    (hB : across g S B ⊆ D) (hC : across g S C ⊆ D)
    (hcap : ∀ e, 0 ≤ cap e)
    (hmin : ∀ W ⊆ S, W.Nonempty → (S \ W).Nonempty →
      α ≤ ∑ e ∈ across g S W, cap e) :
    2 * α ≤ ∑ e ∈ D, cap e := by
  let l (v : V) := (decide (v ∈ B),decide (v ∈ C))
  have hs (e) (he : e ∈ A) : port g S e ∈ S ∧
      l (port g S e) = (decide (e ∈ k.val), decide (e ∈ t.val)) := by
    have hA := ha he
    refine ⟨(port_side hA (Subset.refl S)).mpr hA,?_⟩
    simp [l,← hk,← ht,he,port_side hA hb,port_side hA hc]
  have hit (e) (a b : Bool) (he : e ∈ A) (h1 : e ∈ k.val ↔ a = true)
      (h2 : e ∈ t.val ↔ b = true) : ∃ v ∈ S, l v = (a,b) :=
    ⟨_,(hs e he).1,(hs e he).2.trans (by simp [h1,h2])⟩
  apply label_cost l _ _ hcap hmin
  · have hd : (A.erase o).card = 3 := by rw [card_erase_of_mem ho,h4]
    obtain ⟨hk',hk''⟩ := mem_powersetCard.mp k.property
    obtain ⟨ht',ht''⟩ := mem_powersetCard.mp t.property
    have hi := pair_inter hd.le hk' ht' hk'' ht'' (fun h => hne (Subtype.ext h))
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (k.val ∩ t.val).card by omega)
    obtain ⟨v,hv⟩ := sdiff_nonempty.mpr (show ¬ k.val ⊆ t.val by
      intro h; rw [inter_eq_left.mpr h] at hi; omega)
    obtain ⟨w,hw⟩ := sdiff_nonempty.mpr (show ¬ t.val ⊆ k.val by
      intro h; rw [inter_eq_right.mpr h] at hi; omega)
    have ho1 : o ∉ k.val := fun h => (mem_erase.mp (hk' h)).1 rfl
    have ho2 : o ∉ t.val := fun h => (mem_erase.mp (ht' h)).1 rfl
    rw [mem_inter] at he
    rw [mem_sdiff] at hv hw
    rintro ⟨_|_,_|_⟩
    · exact hit _ _ _ ho (by simp [ho1]) (by simp [ho2])
    · exact hit w _ _ (mem_erase.mp (ht' hw.1)).2 (by simp [hw.2]) (by simp [hw.1])
    · exact hit v _ _ (mem_erase.mp (hk' hv.1)).2 (by simp [hv.1]) (by simp [hv.2])
    exact hit e _ _ (mem_erase.mp (hk' he.1)).2 (by simp [he.1]) (by simp [he.2])
  · intro e he hn
    by_cases h : (g e).1 ∈ B ↔ (g e).2 ∈ B
    · apply hC
      exact mem_inter.mpr ⟨he,mem_border.mpr fun h' =>
        hn (Prod.ext (decide_eq_decide.mpr h) (decide_eq_decide.mpr h'))⟩
    exact hB (mem_inter.mpr ⟨he,mem_border.mpr h⟩)

#print axioms four_cells

end
end RailBridge.ShorePrice
