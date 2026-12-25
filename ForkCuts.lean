import ForkAgreement
import Prescribed.Separators

/-!
# Proper cuts after two different pairings

At most one of the three pairings can give a four-edge cut with three or
more vertices on each side. Hence one of any two eligible pairings gives
a smaller graph whose only proper four-edge cuts isolate a pair of vertices.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

omit [DecidableEq E] in
private theorem cut_compl (g : E → V × V) (S : Finset V) :
    boundary g (fun w => decide (w ∈ Sᶜ)) = boundary g (fun w => decide (w ∈ S)) := by
  simp [boundary,jump]

/-- The cut of the other pairing crosses both new edges. The two opposite
corners cannot each have two vertices. -/
private theorem Arms.opposite (h : Arms g v p a) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (S T : Finset (Rest v)) (hs : 2 ≤ S.card) (hs' : 2 ≤ Sᶜ.card)
    (hc : boundary (smooth g a) (fun w => decide (w ∈ S)) = 4)
    (ht : boundary (smooth g a) (fun w => decide (w ∈ T)) ≤ 6)
    (h₁ : a 0 ∈ T ↔ a 1 ∉ T) (h₂ : a 2 ∈ T ↔ a 3 ∉ T) :
    (S ∩ T).card ≤ 1 ∨ (Sᶜ ∩ Tᶜ).card ≤ 1 := by
  by_contra! hbad
  have hq := h.quartic hl hg h6
  obtain ⟨h01,h23,h02⟩ := h.four_cut hl h6 S hs hs' hc
  have large (U : Finset (Rest v)) (hu : 2 ≤ U.card) (hu' : 2 ≤ Uᶜ.card)
      (hcut : ¬ ((a 0 ∈ U ↔ a 1 ∈ U) ∧ (a 2 ∈ U ↔ a 3 ∈ U))) :
      6 ≤ boundary (smooth g a) (fun w => decide (w ∈ U)) := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Uᶜ.card by omega)
    have := hq.cuts (fun w => decide (w ∈ U)) ⟨i,j,by simp [hi,mem_compl.mp hj]⟩
    obtain ⟨n,hn⟩ := cut_even hq U
    by_contra! hlt
    obtain ⟨ha,hb,_⟩ := h.four_cut hl h6 U hu hu' (by omega)
    exact hcut ⟨ha,hb⟩
  have hi := large (S ∩ T) hbad.1
    (hs'.trans (card_le_card (by
      intro w hw
      exact mem_compl.mpr fun he => mem_compl.mp hw (mem_inter.mp he).1))) (by
      simp only [mem_inter,← h01,← h23,h02,h₁,h₂]
      by_cases hx : a 2 ∈ S <;> simp [hx])
  have hu := large (S ∪ T) (hs.trans (card_le_card subset_union_left))
    (by rw [compl_union]; exact hbad.2) (by
      simp only [mem_union,← h01,← h23,h02,h₁,h₂]
      by_cases hx : a 2 ∈ S <;> simp [hx])
  have hh := Uniform.border_submod (smooth g a) S T
  simp only [card_border_boundary] at hh
  omega

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem cross_bits (j k : Fin 4) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k)
    (f : Fin 4 → Prop) (h₁ : f (rerank k 0) ↔ f (rerank k 1))
    (h₂ : f (rerank k 2) ↔ f (rerank k 3)) (h₃ : f (rerank k 0) ↔ ¬ f (rerank k 2)) :
    (f (rerank j 0) ↔ ¬ f (rerank j 1)) ∧ (f (rerank j 2) ↔ ¬ f (rerank j 3)) := by
  have hi : ∀ i k : Fin 4, k ≠ 0 → i ≠ 0 → i ≠ k →
      i = rerank k 2 ∨ i = rerank k 3 := by decide
  have key (i) (he : i ≠ 0) (hne : i ≠ k) : f 0 ↔ ¬ f i := by
    rw [rerank_fix hk] at h₃
    rcases hi i k hk he hne with h|h
    · rwa [h]
    · rwa [h,← h₂]
  have hc : ∀ j k : Fin 4, j ≠ 0 → k ≠ 0 → j ≠ k →
      (rerank j 2 = k ∧ rerank j 3 ≠ 0 ∧ rerank j 3 ≠ k) ∨
      (rerank j 3 = k ∧ rerank j 2 ≠ 0 ∧ rerank j 2 ≠ k) := by decide
  have hfix (i) : rerank i 1 = i := Equiv.swap_apply_left _ _
  rw [rerank_fix hk,hfix] at h₁
  rw [rerank_fix hj,hfix]
  refine ⟨key j hj hjk,?_⟩
  rcases hc j k hj hk hjk with ⟨he,hi,hne⟩|⟨he,hi,hne⟩
  · rw [he,← h₁]
    exact key _ hi hne
  · rw [he,← h₁,key _ hi hne,not_not]

omit [Fintype V] [DecidableEq E] in
private theorem smooth_change (g : E → V × V) (a b : Fin 4 → Rest v) (f : Rest v → Bool) :
    boundary (smooth g a) f ≤ boundary (smooth g b) f + 2 := by
  simp only [boundary,Fintype.sum_sum_type,Fintype.sum_bool,smooth]
  have aux (x y : Bool) : jump x y ≤ 1 := by unfold jump; split <;> decide
  have := aux (f (a 0)) (f (a 1))
  have := aux (f (a 2)) (f (a 3))
  omega

/-- Only one pairing can have a four-edge cut with three or more vertices
on each side. This conclusion applies to every two different pairings. -/
theorem Arms.two_pairings (h : Arms g v p a) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) :
    ∃ i ∈ ({j,k} : Finset (Fin 4)), ∀ S : Finset (Rest v), 3 ≤ S.card → 3 ≤ Sᶜ.card →
      6 ≤ boundary (smooth g (a ∘ rerank i)) (fun w => decide (w ∈ S)) := by
  by_contra! hbad
  have bad (i) (hi : i ∈ ({j,k} : Finset (Fin 4))) :
      ∃ S : Finset (Rest v), 3 ≤ S.card ∧ 3 ≤ Sᶜ.card ∧
        boundary (smooth g (a ∘ rerank i)) (fun w => decide (w ∈ S)) = 4 := by
    obtain ⟨S,h₁,h₂,hb⟩ := hbad i hi
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Sᶜ.card by omega)
    have hq := (h.reindex (rerank i)).quartic hl hg h6
    have := hq.cuts (fun w => decide (w ∈ S)) ⟨x,y,by simp [hx,mem_compl.mp hy]⟩
    obtain ⟨n,hn⟩ := cut_even hq S
    exact ⟨S,h₁,h₂,by omega⟩
  obtain ⟨S,hs,hs',hS⟩ := bad j (by simp)
  obtain ⟨T,ht,ht',hT⟩ := bad k (by simp)
  obtain ⟨ha,hb,hc⟩ := (h.reindex (rerank k)).four_cut hl h6 T (by omega) (by omega) hT
  obtain ⟨h₁,h₂⟩ := cross_bits j k hj hk hjk (fun i => a i ∈ T) ha hb hc
  have hT' : boundary (smooth g (a ∘ rerank j)) (fun w => decide (w ∈ T)) ≤ 6 :=
    (smooth_change g _ (a ∘ rerank k) _).trans (by rw [hT])
  have hA := (h.reindex (rerank j)).opposite hg hl h6 S T (by omega) (by omega) hS hT' h₁ h₂
  have hB := (h.reindex (rerank j)).opposite hg hl h6 S Tᶜ (by omega) (by omega) hS
    (by rwa [cut_compl]) (by simp [h₁]) (by simp [h₂])
  rw [compl_compl] at hB
  have split (X Y : Finset (Rest v)) : (X ∩ Y).card + (X ∩ Yᶜ).card = X.card := by
    rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff]
  have ha := split S T
  have hb := split Sᶜ T
  have hc := split T S
  have hd := split Tᶜ S
  rw [inter_comm T S,inter_comm T Sᶜ] at hc
  rw [inter_comm Tᶜ S,inter_comm Tᶜ Sᶜ] at hd
  omega

#print axioms Arms.two_pairings
end
end RailBridge.Paired
