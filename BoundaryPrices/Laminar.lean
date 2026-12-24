import BoundaryPrices.Tables

/-!
# One replacement for a laminar family
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {S : Finset V}
  {w : E → ℝ} {C : V → (E → Bool) → ℝ}
  {F : Finset (Finset V)} {T : Finset V → Row E → Finset (Row E)}

open scoped Classical

/-- Replace only the interior of S. Every smaller table still applies. -/
theorem Stores.replace (h : Stores g u w C F T S) (hg : Quartic g) (hp : Proper u S)
    {r : Row E} (hr : Valid g u r) (hbelow : ∀ U ∈ F, U ⊂ S → Selected g T U r) :
    ∃ j, Same g S j r ∧ Valid g u (glue g S j r) ∧
      price w C (glue g S j r) ≤ price w C r ∧
      Selected g T S (glue g S j r) ∧ (∀ U ∈ F, U ⊂ S → Selected g T U j) := by
  obtain ⟨k,hk⟩ := h
  let d := takeEdges (border g S) r
  have hs : Same g S r d := by
    intro e he
    simp only [d,takeEdges,if_true,mem_inter,he,and_true,iff_self,and_self]
  choose p hport using hr.active_ports hp.1 hp.2.1 hp.2.2
  have hloc := hr.local_of_active hg (p := p) hport
  have hcand : r ∈ candidates g u F T S d :=
    mem_filter.mpr ⟨mem_univ _,hloc,hs,hbelow⟩
  obtain ⟨j,hj,hv,hc⟩ := (hk d).2.2.2 _ hs r hcand (by simpa only [glue_self] using hr)
  obtain ⟨_,_,he,hsub⟩ := mem_filter.mp ((hk d).1 hj)
  have heq := he.trans hs.symm
  rw [glue_self] at hc
  exact ⟨j,heq,hv,hc,selected_insert r k heq hj (fun d => (hk d).2.2.1),hsub⟩

/-- The same tables work on each subfamily closed under smaller shores. -/
theorem replace_laminar (hg : Quartic g) (hl : RootedClusters.Laminar F)
    (hp : ∀ S ∈ F, Proper u S)
    (ht : ∀ S ∈ F, Stores g u w C F T S) {G : Finset (Finset V)}
    (hG : G ⊆ F) (hdown : ∀ S ∈ G, ∀ U ∈ F, U ⊂ S → U ∈ G)
    {r : Row E} (hr : Valid g u r) :
    ∃ j, Valid g u j ∧ price w C j ≤ price w C r ∧
      (∀ e, (∀ S ∈ G, e ∉ inside g S) → j.x e = r.x e ∧ (e ∈ j.H ↔ e ∈ r.H)) ∧
      ∀ S ∈ G, Selected g T S j := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with he|hn
    · subst G
      exact ⟨r,hr,le_rfl,by simp⟩
    obtain ⟨S,hS,hmax⟩ := exists_max_image G card hn
    have hsF := hG hS
    have hsub := (erase_subset S G).trans hG
    have hdown' : ∀ U ∈ G.erase S, ∀ A ∈ F, A ⊂ U → A ∈ G.erase S := by
      intro U hU A hA hAU
      have hUG := (mem_erase.mp hU).2
      refine mem_erase.mpr ⟨?_,hdown U hUG A hA hAU⟩
      intro heq
      subst A
      exact (not_lt.mpr (hmax U hUG)) (card_lt_card hAU)
    obtain ⟨i,hi,hle,hout,hused⟩ := ih _ (erase_ssubset hS) hsub hdown'
    have hdesc (U) (hU : U ∈ F) (hUS : U ⊂ S) : Selected g T U i :=
      hused U (mem_erase.mpr ⟨ne_of_ssubset hUS,hdown S hS U hU hUS⟩)
    obtain ⟨j,hsame,hv,hcost,hs,hsmall⟩ := (ht _ hsF).replace hg (hp _ hsF) hi hdesc
    refine ⟨glue g S j i,hv,hcost.trans hle,?_,?_⟩
    · intro e he
      have hn := he S hS
      have h := hout e (fun U hU => he U (mem_erase.mp hU).2)
      simpa only [glue,if_neg hn,mem_union,mem_sdiff,mem_inter,hn,and_false,
        not_false_eq_true,and_true,false_or] using h
    · intro U hU
      by_cases hEq : U = S
      · exact hEq.symm ▸ hs
      have huf := hG hU
      rcases hl U huf S hsF with h | h | h
      · exact (selected_left hsame h).mpr (hsmall _ huf ⟨h,fun h' => hEq (Subset.antisymm h h')⟩)
      · exact (hEq (eq_of_subset_of_card_le h (hmax U hU)).symm).elim
      · exact (selected_right h).mpr (hused U (mem_erase.mpr ⟨hEq,hU⟩))

#print axioms replace_laminar

/-- Six cut edges cost at most four choices times two per repair if each
color occurs at least twice. In all other cases the multiplier is eight. -/
theorem Stores.six_bound (h : Stores g u w C F T S) (d : Row E)
    (h6 : (border g S).card = 6) :
    (T S d).card ≤
      (if 2 ≤ (color d.x false ∩ border g S).card ∧
          2 ≤ (color d.x true ∩ border g S).card then 4 else 8) *
        2 ^ (d.H ∩ border g S).card := by
  refine (h.bound d).trans ?_
  have hcounts := color_count g S d.x false
  simp only [Bool.not_false,h6] at hcounts
  unfold limit
  split
  · have hpos : 1 ≤ 2 ^ (d.H ∩ border g S).card := Nat.one_le_pow _ _ (by decide)
    split <;> omega
  · split
    · rename_i hp
      have hwidth := cut_width g S u d hp
      rw [h6] at hwidth
      by_cases hf : 2 ≤ (color d.x false ∩ border g S).card <;>
        by_cases ht : 2 ≤ (color d.x true ∩ border g S).card <;>
        simp only [hf,ht,ite_true,ite_false,and_self,true_and,false_and] at hwidth ⊢
      · rw [show (4:ℕ) = 2^2 by decide,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        omega
      all_goals
        rw [show (8:ℕ) = 2^3 by decide,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        omega
    · exact Nat.zero_le _

/-- The same tables preserve all root prescriptions and their price bounds. -/
theorem laminar_price_reply (hg : Quartic g) (hl : RootedClusters.Laminar F)
    (hp : ∀ S ∈ F, Proper u S) (w : E → ℝ) (hc : ∀ v, StarPrice (star g v) (C v)) :
    ∃ T, (∀ S ∈ F, Stores g u w C F T S) ∧
      (PriceReply g u w C ↔ ∃ P, StarPrice (star g u) P ∧ ∀ y : E → Bool,
        Even (∑ e ∈ star g u, (y e).toNat) →
        ∃ r, Valid g u r ∧ (∀ e ∈ star g u, r.x e = y e) ∧
          price w C r ≤ (∑ e, w e) + P y ∧ ∀ S ∈ F, Selected g T S r) := by
  obtain ⟨T,hT⟩ := tables_exist hg hc hp w
  refine ⟨T,hT,?_,?_⟩
  · rintro ⟨P,hP,h⟩
    refine ⟨P,hP,?_⟩
    intro y hy
    obtain ⟨x,H,hx,hxroot,ha,hcost⟩ := h y hy
    obtain ⟨j,hj,hle,hout,hs⟩ :=
      replace_laminar hg hl hp hT (Subset.refl _) (fun _ _ _ hU _ => hU)
        (r := ⟨x,H⟩) ⟨hx,ha⟩
    refine ⟨j,hj,?_,hle.trans hcost,hs⟩
    intro e he
    refine (hout e ?_).1.trans (hxroot e he)
    intro S hS hi
    have hne (v) (hv : v ∈ S) : v ≠ u := by rintro rfl; exact (hp _ hS).1 hv
    obtain ⟨h1,h2⟩ := mem_inside.mp hi
    simp [Paired.star,hne _ h1,hne _ h2] at he
  · rintro ⟨P,hP,h⟩
    refine ⟨P,hP,?_⟩
    intro y hy
    obtain ⟨r,hr,hrx,hcost,_⟩ := h y hy
    exact ⟨r.x,r.H,hr.1,hrx,hr.2,hcost⟩

#print axioms Stores.six_bound
#print axioms laminar_price_reply

end
end RailBridge.ShorePrice
