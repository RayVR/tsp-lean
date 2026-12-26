import MenuPrices
import JoinMass

/-!
# Two prices at an interface with split and unsplit actions

A split on the left is compatible with a right action unless that action bans it.
The right action can ban none, one or all of the splits.
-/

namespace RailBridge.Interface
open Finset
open scoped Matrix
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    {p : I → ℝ} {q : J → ℝ} {l : X → I} {r : Y → J} {R : X → Y → Prop}
    {a : X → ℝ} {b : Y → ℝ} {B : ℝ}

open Classical

variable {K : Type} {L : X → K → Prop} {H : Y → K → Prop} {c : X → Y → ℝ}

open Join

/-- Charge t for a split. Charge s more for the specified split. -/
def charge (L : X → K → Prop) (k : K) (t s : ℝ) (i : X) : ℝ :=
  (if ∃ j, L i j then t else 0) + (if L i k then s else 0)

/-- Allow t if some split fits. Allow s more if the specified split fits. -/
def credit (H : Y → K → Prop) (k : K) (t s : ℝ) (j : Y) : ℝ :=
  (if ∀ i, H j i then 0 else t) + (if H j k then 0 else s)

omit [Fintype X] [Fintype Y] in
theorem charge_le_credit (k : K) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {i : X} {j : Y} (h : Compatible L H i j) :
    charge L k t s i ≤ credit H k t s j := by
  unfold charge credit
  apply add_le_add
  · split
    next he =>
      obtain ⟨k',hk'⟩ := he
      rw [if_neg (fun hf => h k' hk' (hf k'))]
    split <;> simp [ht]
  · split
    next he => rw [if_neg (h k he)]
    split <;> simp [hs]

/-- Compress arbitrary dual prices into one preferred split and two nonnegative prices.
The left action has at most one split. Two distinct bans on the right imply all bans. -/
theorem two_prices [Nonempty K] [Nonempty X] [Nonempty Y]
    (hl : ∀ i k k', L i k → L i k' → k = k')
    (hr : ∀ j k k', H j k → H j k' → k ≠ k' → ∀ h, H j h)
    (u : X → ℝ) (v : Y → ℝ) (h : ∀ i j, Compatible L H i j → u i ≤ v j) :
    ∃ (k : K) (t s z : ℝ), 0 ≤ t ∧ 0 ≤ s ∧
      (∀ i, u i ≤ z + charge L k t s i) ∧ (∀ j, z + credit H k t s j ≤ v j) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ u univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_min_image univ v univ_nonempty
  by_cases hle : u i ≤ v j
  · refine ⟨Classical.arbitrary K,0,0,v j,le_rfl,le_rfl,fun a => ?_,fun b => ?_⟩
    · simpa [charge] using (hi a (mem_univ _)).trans hle
    · simpa [credit] using hj b (mem_univ _)
  have hn : ¬ Compatible L H i j := fun hc => hle (h i j hc)
  unfold Compatible at hn
  push_neg at hn
  obtain ⟨k,hk,_⟩ := hn
  let S := insert (v j) ((univ.filter fun a => ¬ L a k).image u)
  have hnS : S.Nonempty := insert_nonempty _ _
  let m := S.max' hnS
  have hbase : v j ≤ m := le_max' S _ (mem_insert_self _ _)
  have htop : m ≤ u i := by
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact le_of_not_ge hle
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hi a (mem_univ _)
  refine ⟨k,m - v j,u i - m,v j,sub_nonneg.mpr hbase,sub_nonneg.mpr htop,?_,?_⟩
  · intro a
    by_cases ha : L a k
    · rw [charge,if_pos (show ∃ b, L a b from ⟨k,ha⟩),if_pos ha]
      linarith [hi a (mem_univ _)]
    rw [charge,if_neg ha,add_zero]
    split
    · have h' : u a ≤ m := le_max' S _ (mem_insert_of_mem
        (mem_image_of_mem u (mem_filter.mpr ⟨mem_univ a,ha⟩)))
      linarith
    next he =>
      rw [add_zero]
      exact h a j (fun b hb => (he ⟨b,hb⟩).elim)
  intro b
  by_cases hb : ∀ a, H b a
  · simpa [credit,hb] using hj b (mem_univ _)
  rw [credit,if_neg hb]
  by_cases hb' : H b k
  · rw [if_pos hb',add_zero,add_sub_cancel]
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hj b (mem_univ _)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    apply h
    intro l hl' hbl
    exact hb (hr b k l hb' hbl (fun he => (mem_filter.mp ha).2 (he.symm ▸ hl')))
  rw [if_neg hb']
  have hc : Compatible L H i b := by
    intro l hl'
    rwa [hl i l k hl' hk]
  linarith [h i b hc]

#print axioms charge_le_credit
#print axioms two_prices

/-- The exact price test uses one split k, a price t for any split and an extra price s for k. -/
theorem pays_iff_two [Nonempty K] [Nonempty X] [Nonempty Y]
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    (hL : ∀ i k k', L i k → L i k' → k = k')
    (hH : ∀ j k k', H j k → H j k' → k ≠ k' → ∀ h, H j h)
    (hR : ∀ i j, R i j ↔ Compatible L H i j) (hc : ∀ i j, R i j → c i j = a i + b j) :
    Pays p q l r R c B ↔
    ∀ k (t s : ℝ), 0 ≤ t → 0 ≤ s →
    mean p q (menu hl (fun i => a i + charge L k t s i))
      (menu hr (fun j => b j - credit H k t s j)) ≤ B := by
  constructor
  · intro h k t s ht hs
    apply h.menus hl hr
    intro i j hij
    rw [hc i j hij]
    linarith only [charge_le_credit k ht hs ((hR i j).mp hij)]
  intro h
  apply pays_iff.mpr
  intro u v huv
  obtain ⟨k,t,s,z,ht,hs,hu,hv⟩ := two_prices hL hH (fun i => u (l i) - a i)
    (fun j => b j - v (r j)) fun i j hij => by
      have h' := huv i j ((hR i j).mpr hij)
      rw [hc i j ((hR i j).mpr hij)] at h'
      dsimp only
      linarith
  rw [← mean_shift he u v z]
  refine le_trans (mean_le_menus hp hq hl hr ?_ ?_) (h k t s ht hs)
  · intro i
    dsimp only
    linarith [hu i]
  · intro j
    dsimp only
    linarith [hv j]

/-- If each right action accepts some split, the second price suffices. -/
theorem pays_iff_one [Nonempty K] [Nonempty X] [Nonempty Y]
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    (hL : ∀ i k k', L i k → L i k' → k = k')
    (hH : ∀ j k k', H j k → H j k' → k ≠ k' → ∀ h, H j h)
    (hR : ∀ i j, R i j ↔ Compatible L H i j) (hc : ∀ i j, R i j → c i j = a i + b j)
    (hn : ∀ j, ¬ ∀ k, H j k) :
    Pays p q l r R c B ↔
    ∀ k (s : ℝ), 0 ≤ s →
    mean p q (menu hl (fun i => a i + charge L k 0 s i))
      (menu hr (fun j => b j - credit H k 0 s j)) ≤ B := by
  rw [pays_iff_two hp hq he hl hr hL hH hR hc]
  refine ⟨fun h k s hs => h k 0 s le_rfl hs,fun h k t s ht hs => ?_⟩
  rw [← mean_shift he _ _ t]
  refine le_trans (mean_le_menus hp hq hl hr ?_ ?_) (h k s hs)
  · intro i
    have hb := menu_le hl (fun i => a i + charge L k t s i) i
    unfold charge at hb ⊢
    split_ifs at hb ⊢ <;> linarith
  · intro j
    have hb := menu_le hr (fun j => b j - credit H k t s j) j
    simp only [credit,if_neg (hn j)] at hb ⊢
    linarith

#print axioms pays_iff_two
#print axioms pays_iff_one

end
end RailBridge.Interface
