import FactorSwaps.JointCount

/-!
# All pairs of a proper coloring

Three pairs omit a specified color. Only one contains two specified distinct colors.
A relabeling of proper colorings gives each pair the same distribution.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

open scoped Classical

abbrev Duo := ↥((univ : Finset (Fin 4)).powersetCard 2)

theorem duo_card : Fintype.card Duo = 6 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  decide

theorem duo_size (i : Duo) : i.val.card = 2 := (mem_powersetCard.mp i.property).2

def duo (a b : Fin 4) (h : a ≠ b) : Duo :=
  ⟨{a,b},mem_powersetCard.mpr ⟨subset_univ _,by simp [h]⟩⟩

theorem duo_eq {i : Duo} {a b : Fin 4} (h : a ≠ b) (ha : a ∈ i.val) (hb : b ∈ i.val) :
    i = duo a b h := by
  apply Subtype.ext
  exact (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    (by rw [duo_size]; simp [h])).symm

theorem omit_colors (S : Finset (Fin 4)) :
    (univ.filter fun i : Duo => Disjoint i.val S).card = (4 - S.card).choose 2 := by
  rw [show 4 - S.card = Sᶜ.card by rw [card_compl,Fintype.card_fin],← card_powersetCard]
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro i hi
    exact mem_powersetCard.mpr ⟨fun c hc => mem_compl.mpr
      (disjoint_left.mp (mem_filter.mp hi).2 hc),duo_size i⟩
  intro T ht
  obtain ⟨hs,hn⟩ := mem_powersetCard.mp ht
  exact ⟨⟨T,mem_powersetCard.mpr ⟨subset_univ _,hn⟩⟩,
    mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr fun _ h => mem_compl.mp (hs h)⟩,rfl⟩

theorem omit_one (a : Fin 4) : (univ.filter fun i : Duo => a ∉ i.val).card = 3 := by
  simpa [disjoint_singleton_right,show (4-1 : ℕ).choose 2 = 3 by decide] using omit_colors {a}

theorem use_one (a : Fin 4) : (univ.filter fun i : Duo => a ∈ i.val).card = 3 := by
  have h := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i : Duo => a ∈ i.val)
  rw [omit_one,card_univ,duo_card] at h
  omega

theorem use_two {a b : Fin 4} (h : a ≠ b) :
    (univ.filter fun i : Duo => a ∈ i.val ∧ b ∈ i.val).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨duo a b h,?_⟩
  ext i
  rw [mem_filter,mem_singleton]
  refine ⟨fun hi => duo_eq h hi.2.1 hi.2.2,?_⟩
  rintro rfl
  simp [duo]

def factor (k : E → Fin 4) (i : Duo) : Finset E := univ.filter fun e => k e ∈ i.val

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
@[simp] theorem mem_factor {e : E} {i : Duo} : e ∈ factor k i ↔ k e ∈ i.val := by simp [factor]

private theorem relabel (i : Duo) :
    ∃ π : Equiv.Perm (Fin 4), ∀ c, c ∈ i.val ↔ π c = 0 ∨ π c = 1 := by
  obtain ⟨a,b,hab,h⟩ := card_eq_two.mp (duo_size i)
  let p := Equiv.swap a 0
  have h0 : p a = 0 := Equiv.swap_apply_left _ _
  have hn : p b ≠ 0 := fun h' => hab (p.injective (h0.trans h'.symm))
  let π := p.trans (Equiv.swap (p b) 1)
  have ha : π a = 0 := by
    change Equiv.swap (p b) 1 (p a) = 0
    rw [h0,Equiv.swap_apply_of_ne_of_ne hn.symm (by decide)]
  have hb : π b = 1 := Equiv.swap_apply_left _ _
  exact ⟨π,fun c => by rw [h,mem_insert,mem_singleton,← ha,← hb]; simp⟩

omit [DecidableEq E] in
theorem factor_first (k : E → Fin 4) (i : Duo) :
    ∃ π : Equiv.Perm (Fin 4), factor k i = firstPair (π ∘ k) := by
  obtain ⟨π,hπ⟩ := relabel i
  exact ⟨π,by ext; simp [hπ]⟩

theorem factor_two (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k) (i : Duo) :
    Two g (factor k i) := by
  obtain ⟨π,hπ⟩ := factor_first k i
  rw [hπ]
  exact first_two hl (proper_permute hp π)

theorem factor_even (hp : Proper g k) (i : Duo) : EvenParts g (factor k i) := by
  obtain ⟨π,hπ⟩ := factor_first k i
  rw [hπ]
  exact first_even (proper_permute hp π)

omit [Fintype V] in
theorem color_sum {M : Type} [AddCommMonoid M] (g : E → V × V)
    (f : Finset E → M) (i : Duo) :
    ∑ k : Coloring g, f (factor k.val i) = ∑ k : Coloring g, f (firstPair k.val) := by
  obtain ⟨π,hπ⟩ := relabel i
  refine Fintype.sum_equiv (permute g π) _ _ fun k => congrArg f ?_
  change factor k.val i = firstPair (π ∘ k.val)
  ext
  simp [hπ]

omit [Fintype V] in
theorem other_color_sum {M : Type} [AddCommMonoid M] (g : E → V × V)
    (f : Finset E → M) :
    ∑ k : Coloring g, f (univ \ firstPair k.val) = ∑ k : Coloring g, f (firstPair k.val) := by
  rw [← color_sum g f (duo 2 3 (by decide))]
  refine sum_congr rfl fun k _ => congrArg f ?_
  ext e
  simp [duo]
  omega

theorem Girth.six_fee (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) :
    (∑ k : Coloring g, ∑ i : Duo, lengthFee (cell g (factor k.val i) v).card) ≤
      102 * Fintype.card (Coloring g) := by
  rw [sum_comm]
  let f (X : Finset E) := lengthFee (cell g X v).card
  change ∑ i : Duo, ∑ k : Coloring g, f (factor k.val i) ≤ _
  simp_rw [color_sum g f]
  rw [sum_const,smul_eq_mul,card_univ,duo_card]
  unfold f
  have := hg.return_fee hl v
  omega

#print axioms Girth.six_fee

end
end RailBridge.FactorSwap
