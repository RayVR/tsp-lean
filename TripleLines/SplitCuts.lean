import TripleLines.Price

/-!
# The cut between two paths in one factor
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E ⊕ Fin 3 → V × V} {k : E ⊕ Fin 3 → Fin 4}
    {i j : Fin 3 × Bool} {x y : V → Bool}

omit [Fintype V] [DecidableEq V] in
private theorem other_bounds (k : E ⊕ Fin 3 → Fin 4) (P : Finset (E ⊕ Fin 3))
    (hc : ∀ d, 4 ≤ ((univ.filter fun e => k e ≠ d) ∩ P).card) :
    6 ≤ P.card ∧ ∀ d, (edges k d ∩ P).card + 4 ≤ P.card := by
  have ha (d) := (Nat.add_le_add_left (hc d) _).trans_eq (other_three k P d)
  have hs := color_sum k P
  rw [Fin.sum_univ_four] at hs
  have h₀ := ha 0
  have h₁ := ha 1
  have h₂ := ha 2
  have h₃ := ha 3
  exact ⟨by omega,ha⟩

private theorem eight_of_one (hp : Proper g k)
    (hc : ∀ d, 4 ≤ ((univ.filter fun e => k e ≠ d) ∩ changes g x).card)
    {a : Fin 4} (ha : (edges k a ∩ changes g x).card = 1) :
    8 ≤ boundary g x := by
  rw [← changes_bool]
  by_contra! h
  have ht := other_bounds k _ hc
  have hu (d : Fin 4) : ((edges k d ∩ changes g x).card : ZMod 2) =
      ∑ v, ((x v).toNat : ZMod 2) := by
    rw [hp.label_sum d (fun v => (x v).toNat),← boundary_cast_two (g := g) _ x]
    congr 1
    rw [boundary,sum_coe_sort (edges k d) (fun e => jump (x (g e).1) (x (g e).2))]
    simp [changes,inter_filter,card_filter,jump]
  have hodd (d : Fin 4) : (edges k d ∩ changes g x).card = 1 ∨
      (edges k d ∩ changes g x).card = 3 := by
    have he := (hu d).trans (hu a).symm
    rw [ha] at he
    have := ht.2 d
    have ho : ∀ n : Fin 4, (n.val : ZMod 2) = (1 : ℕ) → n.val = 1 ∨ n.val = 3 := by decide
    exact ho ⟨(edges k d ∩ changes g x).card,by omega⟩ he
  have hs := color_sum k (changes g x)
  rw [Fin.sum_univ_four] at hs
  have h₀ := hodd 0
  have h₁ := hodd 1
  have h₂ := hodd 2
  have h₃ := hodd 3
  have hh₀ := ht.2 0
  have hh₁ := ht.2 1
  have hh₂ := ht.2 2
  have hh₃ := ht.2 3
  omega

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
private theorem disjoint_ends (hs : Function.Injective (fun t : Fin 3 × Bool => side (g (.inr t.1)) t.2))
    {u v : Fin 3} (huv : u ≠ v)
    (hu : x (g (.inr u)).1 ≠ x (g (.inr u)).2)
    (hv : x (g (.inr v)).1 ≠ x (g (.inr v)).2) (t : Bool) : 2 ≤ minority x t := by
  have hh {w} (h : x (g (.inr w)).1 ≠ x (g (.inr w)).2) :
      ∃ b, x (side (g (.inr w)) b) ≠ t := by
    by_contra! hn
    exact h ((hn false).trans (hn true).symm)
  obtain ⟨a,ha⟩ := hh hu
  obtain ⟨b,hb⟩ := hh hv
  rw [minority_card]
  exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,ha⟩,_,mem_filter.mpr ⟨mem_univ _,hb⟩,
    fun h => huv (congrArg Prod.fst (hs (a₁ := (u,a)) (a₂ := (v,b)) h))⟩

omit [Fintype V] [DecidableEq V] in
private theorem unique_crossing (hk : Function.Injective (fun u => k (.inr u)))
    (hx : ∀ e, Sum.inl e ∈ color (cut k i.1) i.2 → x (g (.inl e)).1 = x (g (.inl e)).2)
    (he : ∀ u ∈ color (ports (cut k) i.1) i.2, x (g (.inr u)).1 ≠ x (g (.inr u)).2)
    {u} (hu : u ∈ color (ports (cut k) i.1) i.2) :
    edges k (k (.inr u)) ∩ changes g x = {Sum.inr u} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨by simp [edges,changes,he u hu],?_⟩
  rintro (e|v) hv
  · have hc := (mem_filter.mp (mem_inter.mp hv).1).2
    exact ((mem_filter.mp (mem_inter.mp hv).2).2 (hx e
      (by simpa [color,cut,hc] using (mem_filter.mp hu).2))).elim
  exact congrArg Sum.inr (hk (mem_filter.mp (mem_inter.mp hv).1).2)

theorem split_eight (hp : Proper g k)
    (hc : ∀ b, (∀ t, 2 ≤ minority b t) → ∀ d,
      4 ≤ ((univ.filter fun e => k e ≠ d) ∩ changes g b).card)
    (hs : Function.Injective (fun t : Fin 3 × Bool => side (g (.inr t.1)) t.2))
    (hk : Function.Injective (fun u => k (.inr u)))
    (hx : ∀ e, Sum.inl e ∈ color (cut k i.1) i.2 → x (g (.inl e)).1 = x (g (.inl e)).2)
    (ha : (color (ports (cut k) i.1) i.2).card = 2)
    (he : ∀ u ∈ color (ports (cut k) i.1) i.2, x (g (.inr u)).1 ≠ x (g (.inr u)).2) :
    8 ≤ boundary g x := by
  obtain ⟨u,v,huv,hu⟩ := card_eq_two.mp ha
  have h₁ : u ∈ color (ports (cut k) i.1) i.2 := by simp [hu]
  have h₂ : v ∈ color (ports (cut k) i.1) i.2 := by simp [hu]
  have hh := disjoint_ends hs huv (he u h₁) (he v h₂)
  exact eight_of_one hp (hc x hh) (by rw [unique_crossing hk hx he h₁,card_singleton])

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] in
private theorem shared_port (ha : (color (ports (cut k) i.1) i.2).card = 2)
    (hb : (color (ports (cut k) j.1) j.2).card = 2) :
    ∃ u, u ∈ color (ports (cut k) i.1) i.2 ∧ u ∈ color (ports (cut k) j.1) j.2 := by
  let A := color (ports (cut k) i.1) i.2
  let B := color (ports (cut k) j.1) j.2
  have h := card_union_add_card_inter A B
  have hl := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at hl
  change A.card = 2 at ha
  change B.card = 2 at hb
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  exact ⟨u,mem_inter.mp hu⟩

private theorem matched_cut (hp : Proper g k)
    (hn : PathSubtour.Nonconstant x) {a : Fin 4} (hf : Flat g (edges k a) x)
    (t : Bool) : 2 ≤ minority x t := by
  obtain ⟨v,hv⟩ : ∃ v, x v ≠ t := by
    by_contra! h
    obtain ⟨v,w,hw⟩ := hn
    exact hw ((h v).trans (h w).symm)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (edges k a ∩ star g v).card by rw [hp.star]; decide)
  have h := hf e (mem_inter.mp he).1
  have hm := (mem_filter.mp (mem_inter.mp he).2).2
  have hne : (g e).1 ≠ (g e).2 := by
    intro heq
    rw [heq] at hm
    contradiction
  have hr : x (g e).1 ≠ t := by
    by_cases h₁ : (g e).1 = v
    · exact h₁.symm ▸ hv
    have h₂ : (g e).2 = v := by simpa [h₁] using hm
    rwa [h,h₂]
  rw [minority_card]
  exact one_lt_card.mpr ⟨(g e).1,by simp [hr],(g e).2,by simp [← h,hr],hne⟩

/-- The two cuts agree on a matching. They cannot agree everywhere,
since their two pairs of colors cover a cubic graph. -/
theorem split_difference (hp : Proper g k)
    (hc : ∀ b, (∀ t, 2 ≤ minority b t) → ∀ d,
      4 ≤ ((univ.filter fun e => k e ≠ d) ∩ changes g b).card)
    (hs : Function.Injective (fun t : Fin 3 × Bool => side (g (.inr t.1)) t.2))
    (hk : Function.Injective (fun u => k (.inr u)))
    (hx : ∀ e, Sum.inl e ∈ color (cut k i.1) i.2 → x (g (.inl e)).1 = x (g (.inl e)).2)
    (ha : (color (ports (cut k) i.1) i.2).card = 2)
    (he : ∀ u ∈ color (ports (cut k) i.1) i.2, x (g (.inr u)).1 ≠ x (g (.inr u)).2)
    (hy : ∀ e, Sum.inl e ∈ color (cut k j.1) j.2 → y (g (.inl e)).1 = y (g (.inl e)).2)
    (hb : (color (ports (cut k) j.1) j.2).card = 2)
    (hf : ∀ u ∈ color (ports (cut k) j.1) j.2, y (g (.inr u)).1 ≠ y (g (.inr u)).2)
    (hij : i ≠ j) :
    6 ≤ boundary g (fun v => x v ^^ y v) := by
  let z v := Bool.xor (x v) (y v)
  obtain ⟨u,hu,hu'⟩ := shared_port ha hb
  have hj : i.1 ≠ j.1 := by
    intro e
    have hi := (mem_filter.mp hu).2
    rw [e] at hi
    exact hij (Prod.ext e (hi.symm.trans (mem_filter.mp hu').2))
  have hz : Flat g (edges k (k (.inr u))) z := by
    intro e he'
    have h₁ := unique_crossing hk hx he hu
    have h₂ := unique_crossing hk hy hf hu'
    have heq : e ∈ edges k (k (.inr u)) ∩ changes g x ↔
        e ∈ edges k (k (.inr u)) ∩ changes g y := by rw [h₁,h₂]
    simp only [mem_inter,he',true_and,changes,mem_filter,mem_univ] at heq
    exact (by decide : ∀ a b c d : Bool, (a ≠ b ↔ c ≠ d) → Bool.xor a c = Bool.xor b d)
      _ _ _ _ heq
  have hn : PathSubtour.Nonconstant z := by
    by_contra hn
    obtain ⟨d,hd⟩ := (by decide : ∀ a b : Fin 3 × Bool, a.1 ≠ b.1 → ∃ d,
      ∀ c : Fin 4, c ≠ d → pattern a.1.succ c = a.2 ∨ pattern b.1.succ c = b.2) i j hj
    obtain ⟨s,t,hst,hs'⟩ := card_eq_two.mp ha
    have hh := disjoint_ends hs hst (he s (by simp [hs'])) (he t (by simp [hs']))
    have h4 := hc x hh d
    have hsub : (univ.filter fun e => k e ≠ d) ∩ changes g x ⊆ univ.image Sum.inr := by
      rintro (e|v) hv
      · obtain ⟨ha,hb⟩ := mem_inter.mp hv
        rcases hd _ (mem_filter.mp ha).2 with h|h
        · exact ((mem_filter.mp hb).2 (hx e (by simp [color,cut,h]))).elim
        have h₁ := hy e (by simp [color,cut,h])
        exact (hn ⟨(g (.inl e)).1,(g (.inl e)).2,by simpa [z,h₁] using (mem_filter.mp hb).2⟩).elim
      exact mem_image_of_mem _ (mem_univ _)
    have hl := h4.trans ((card_le_card hsub).trans card_image_le)
    simp at hl
  exact (other_bounds k _ (hc z (matched_cut hp hn hz))).1.trans_eq (changes_bool g z)

#print axioms split_eight
#print axioms split_difference

end
end RailBridge.PairRank
