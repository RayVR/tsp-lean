import TripleLines.Insertion

/-!
# Remove at most one label per pair of rows

For three distinct colors, a row can lose a connection only if it uses
two of the three edges. Each damaged row identifies a different pair
on each side of the join.
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    {g : E ⊕ Fin 3 → V × V} {k : E ⊕ Fin 3 → Fin 4}
    {h : F → W × W} {a : Fin 3 → W × W} {r : Fin 3 → F → Bool}
variable {Y : Type} [DecidableEq Y]

omit [Fintype V] [Fintype E] in
theorem small_ports (hk : Function.Injective (fun i => k (.inr i))) (i : Fin 3 × Bool) :
    (color (ports (cut k) i.1) i.2).Nonempty ∧ (color (ports (cut k) i.1) i.2).card ≤ 2 := by
  obtain ⟨x,y,he⟩ := three_colors hk i.1
  have hm : ports (cut k) i.1 x = i.2 ∨ ports (cut k) i.1 y = i.2 :=
    (by decide : ∀ u v w : Bool, u ≠ v → u = w ∨ v = w) _ _ _ he
  constructor
  · rcases hm with h|h
    · exact ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  by_contra! hn
  have hU : color (ports (cut k) i.1) i.2 = univ :=
    eq_univ_of_card _ (by
      have := card_le_univ (color (ports (cut k) i.1) i.2)
      rw [Fintype.card_fin] at this ⊢
      omega)
  have hh (z) : ports (cut k) i.1 z = i.2 :=
    (mem_filter.mp (show z ∈ color (ports (cut k) i.1) i.2 by rw [hU]; exact mem_univ _)).2
  exact he ((hh x).trans (hh y).symm)

omit [Fintype E] in
theorem pair_index (hk : Function.Injective (fun i => k (.inr i)))
    (i j : Fin 3 × Bool) {u v : Fin 3} (huv : u ≠ v)
    (h₁ : u ∈ color (ports (cut k) i.1) i.2) (h₂ : v ∈ color (ports (cut k) i.1) i.2)
    (h₃ : u ∈ color (ports (cut k) j.1) j.2) (h₄ : v ∈ color (ports (cut k) j.1) j.2) :
    i = j := by
  have h : ∀ a b : Fin 4, ∀ s t : Fin 3, a ≠ b →
      pattern s.succ a = pattern s.succ b → pattern t.succ a = pattern t.succ b → s = t := by
    decide
  simp only [color,mem_filter,mem_univ,true_and,ports,cut] at h₁ h₂ h₃ h₄
  have he := h _ _ i.1 j.1 (hk.ne huv) (h₁.trans h₂.symm) (h₃.trans h₄.symm)
  exact Prod.ext he (h₁.symm.trans ((congrArg (fun s : Fin 3 =>
    pattern s.succ (k (.inr u))) he).trans h₃))

omit [Fintype E] in
private theorem count_pairs (hk : Function.Injective (fun i => k (.inr i)))
    (S : Finset (Fin 3 × Bool)) (R : Finset (Fin 3))
    (hc : ∀ i ∈ S, (color (ports (cut k) i.1) i.2).card = 2)
    (hr : ∀ i ∈ S, color (ports (cut k) i.1) i.2 ⊆ R) : S.card ≤ R.card := by
  have h : S.card ≤ (R.powersetCard 2).card := by
    apply card_le_card_of_injOn (fun i : Fin 3 × Bool => color (ports (cut k) i.1) i.2)
    · exact fun i hi => mem_powersetCard.mpr ⟨hr i hi,hc i hi⟩
    intro i hi j _ he
    obtain ⟨u,v,hne,hh⟩ := card_eq_two.mp (hc i hi)
    change color (ports (cut k) i.1) i.2 = color (ports (cut k) j.1) j.2 at he
    apply pair_index hk i j hne <;> simp [← he,hh]
  rw [card_powersetCard] at h
  have ht := card_le_univ R
  rw [Fintype.card_fin] at ht
  exact h.trans ((by decide : ∀ n : Fin 4, Nat.choose n.val 2 ≤ n.val) ⟨R.card,by omega⟩)

private theorem one_label (f : V → Y) (x y : Y) :
    deficit f ≤ deficit ((fun t => if t = x then y else t) ∘ f) + 1 := by
  let q := (fun t => if t = x then y else t) ∘ f
  have hs : univ.image f ⊆ insert x (univ.image q) := by
    intro a ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    by_cases hv : f v = x
    · exact mem_insert.mpr (Or.inl hv)
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨v,mem_univ _,if_neg hv⟩))
  have hh := (card_le_card hs).trans (card_insert_le x _)
  change (univ.image f).card - 1 ≤ (univ.image q).card - 1 + 1
  omega

omit [Fintype V] [DecidableEq Y] in
theorem two_pin_changes {i : Fin 3 × Bool}
    (hk : Function.Injective (fun i => k (.inr i)))
    (he : EvenState g (color (cut k i.1) i.2)) {f : V → Y}
    (hf : ∀ e, Sum.inl e ∈ color (cut k i.1) i.2 →
      f (g (.inl e)).1 = f (g (.inl e)).2) :
    (∀ u ∈ color (ports (cut k) i.1) i.2, f (g (.inr u)).1 = f (g (.inr u)).2) ∨
    (color (ports (cut k) i.1) i.2).card = 2 ∧
      ∀ u ∈ color (ports (cut k) i.1) i.2, f (g (.inr u)).1 ≠ f (g (.inr u)).2 := by
  classical
  by_cases h : ∀ u ∈ color (ports (cut k) i.1) i.2, f (g (.inr u)).1 = f (g (.inr u)).2
  · exact .inl h
  push_neg at h
  obtain ⟨u,hu,hne⟩ := h
  have hm : Sum.inr u ∈ color (cut k i.1) i.2 := by simpa [color,ports] using hu
  let S := color (ports (cut k) i.1) i.2
  have hx : ∃ v ∈ S.erase u, f (g (.inr v)).1 ≠ f (g (.inr v)).2 := by
    by_contra! ht
    exact hne (last_edge he f (.inr u) hm (by
      rintro (e|v) h₁ h₂
      · exact hf e h₁
      exact ht v (mem_erase.mpr ⟨fun h' => h₂ (congrArg Sum.inr h'),by
        simpa [S,color,ports] using h₁⟩)) _ hm)
  obtain ⟨v,hv,hv'⟩ := hx
  have hcard : S.card ≤ 2 := (small_ports hk i).2
  have hc := card_erase_of_mem (show u ∈ S from hu)
  have := card_pos.mpr (show (S.erase u).Nonempty from ⟨_,hv⟩)
  right
  refine ⟨show S.card = 2 by omega,fun w hw => ?_⟩
  by_cases hwu : w = u
  · exact hwu.symm ▸ hne
  have h₁ : (S.erase u).card ≤ 1 := by omega
  have hwv : w = v := card_le_one.mp h₁ _ (mem_erase.mpr ⟨hwu,hw⟩) _ hv
  exact hwv.symm ▸ hv'

/-- At most one identification suffices, even when the two active
edges lie on the same circuit on each side. -/
theorem coarsen_pairs (hk : Function.Injective (fun i => k (.inr i)))
    (ht : SixRows g (cut k)) (f : Fin 3 × Bool → V ⊕ W → Y)
    (hf : ∀ i, Flat (extend g h a) (color (extendRows (cut k) r i.1) i.2) (f i)) :
    ∃ (φ : Fin 3 × Bool → Y → Y) (B : Finset (Fin 3 × Bool)),
      (∀ i, Flat g (color (cut k i.1) i.2) (φ i ∘ f i ∘ Sum.inl)) ∧
      (∑ i, deficit (f i)) ≤ (∑ i, deficit (φ i ∘ f i)) + B.card ∧
      (∀ i ∈ B, (color (ports (cut k) i.1) i.2).card = 2 ∧
        ∀ u ∈ color (ports (cut k) i.1) i.2, f i (.inl (g (.inr u)).1) ≠ f i (.inl (g (.inr u)).2)) ∧
      B.card ≤ (changes (g ∘ Sum.inr) (fun v i => f i (.inl v))).card ∧
      B.card ≤ (changes a (fun w i => f i (.inr w))).card := by
  classical
  let S (i : Fin 3 × Bool) := color (ports (cut k) i.1) i.2
  let L (i : Fin 3 × Bool) (v : V) := f i (.inl v)
  let B := univ.filter fun i => ∃ u ∈ S i, L i (g (.inr u)).1 ≠ L i (g (.inr u)).2
  have hl (i : Fin 3 × Bool) (e) (he : .inl e ∈ color (cut k i.1) i.2) :
      L i (g (.inl e)).1 = L i (g (.inl e)).2 :=
    hf i (.inl e) (by simpa [color,extendRows] using he)
  have hd (i) (hi : i ∈ B) :
      (S i).card = 2 ∧ ∀ u ∈ S i, L i (g (.inr u)).1 ≠ L i (g (.inr u)).2 := by
    obtain ⟨u,hu,hne⟩ := (mem_filter.mp hi).2
    exact (two_pin_changes hk (ht.even _ _) (hl i)).resolve_left fun h => hne (h u hu)
  have hc (i) : ∃ φ : Y → Y, Flat g (color (cut k i.1) i.2) (φ ∘ L i) ∧
      deficit (f i) ≤ deficit (φ ∘ f i) + (if i ∈ B then 1 else 0) := by
    by_cases hi : i ∈ B
    · obtain ⟨u,hu,_⟩ := (mem_filter.mp hi).2
      let q (x : Y) := if x = L i (g (.inr u)).1 then L i (g (.inr u)).2 else x
      refine ⟨q,?_,by rw [if_pos hi]; exact one_label _ _ _⟩
      have he : q (L i (g (.inr u)).1) = q (L i (g (.inr u)).2) := by simp [q]
      have hu' := (two_pin_changes hk (ht.even i.1 i.2) (f := q ∘ L i)
        (fun e h => congrArg q (hl i e h))).resolve_right (fun h => h.2 u hu he)
      rintro (e|v) hv
      · exact congrArg q (hl i e hv)
      exact hu' v (by simpa [color,ports] using hv)
    refine ⟨id,?_,by simp [hi]⟩
    rintro (e|u) he
    · exact hl i e he
    exact Classical.byContradiction fun hn => hi
      (mem_filter.mpr ⟨mem_univ _,u,by simpa [S,color,ports] using he,hn⟩)
  choose φ hφ hprice using hc
  refine ⟨φ,B,hφ,?_,hd,count_pairs hk B _ (fun i hi => (hd i hi).1) ?_,
    count_pairs hk B _ (fun i hi => (hd i hi).1) ?_⟩
  · have hh := sum_le_sum (s := univ) fun i _ => hprice i
    simpa only [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter] using hh
  · intro i hi u hu
    exact mem_filter.mpr ⟨mem_univ _,fun he => (hd i hi).2 u hu (congrFun he i)⟩
  intro i hi u hu
  have he (b) : L i (side (g (.inr u)) b) = f i (.inr (side (a u) b)) :=
    hf i (.inr (.inl (u,b))) (by simpa [color,ports,extendRows] using hu)
  exact mem_filter.mpr ⟨mem_univ _,fun hx => (hd i hi).2 u hu
    ((he false).trans ((congrFun hx i).trans (he true).symm))⟩

#print axioms coarsen_pairs

end
end RailBridge.PairRank
