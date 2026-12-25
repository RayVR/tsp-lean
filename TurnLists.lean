import TurnCenters
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Fixed numbers of rows for signed comparisons

An edge can have a different offset in each row. Its offsets must sum
to zero modulo two. Assign an even column to each vertex so that each
comparison is true in two thirds of the rows.
-/

namespace RailBridge.Signs

open Finset
open scoped Classical symmDiff
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {k : ℕ}

omit [Fintype V] [Fintype I] in
private lemma next_comparison {S : Finset V} {i v : V}
    (c x : V → Finset I) (h : (S.filter (G.Adj v)).card ≤ 2) (hi : i ∈ S)
    (ha : G.Adj v i) (hc : ∀ u, G.Adj v u → (c u).card % 2 = 0)
    (hx : ∀ u ∈ S.erase i, (x u).card % 2 = 0) :
    ∃ w : Finset I, w.card % 2 = 0 ∧
      ∀ u ∈ S.erase i, G.Adj v u → w = c i ∆ (x u ∆ c u) := by
  let T := (S.filter (G.Adj v)).erase i
  have ht : T.card ≤ 1 := by
    unfold T
    rw [card_erase_of_mem (mem_filter.mpr ⟨hi,ha⟩)]
    omega
  have mem (u : V) (hu : u ∈ S.erase i) (hau : G.Adj v u) : u ∈ T :=
    mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_filter.mpr ⟨mem_of_mem_erase hu,hau⟩⟩
  rcases T.eq_empty_or_nonempty with he|⟨a,h₁⟩
  · refine ⟨∅,by simp,fun u hu hau => ?_⟩
    exact absurd (mem u hu hau) (by simp [he])
  obtain ⟨hne,hmem⟩ := mem_erase.mp h₁
  obtain ⟨hs,hav⟩ := mem_filter.mp hmem
  refine ⟨_,xor_even (hc i ha) (xor_even (hx a (mem_erase.mpr ⟨hne,hs⟩)) (hc a hav)),?_⟩
  intro u hu hau
  rw [card_le_one_iff.mp ht (mem u hu hau) h₁]

private lemma fill_words (hn : Fintype.card I = 3 * k)
    (hd : ∀ A : Finset V, A.Nonempty → ∃ i ∈ A, (A.filter (G.Adj i)).card ≤ 2)
    (hg : ∀ i, (univ.filter (G.Adj i)).card ≤ 4)
    (c : V → V → Finset I) (hc : ∀ v u, G.Adj v u → (c v u).card % 2 = 0)
    (hs : ∀ v u, G.Adj v u → c v u = c u v)
    (S : Finset V) (hout : ∀ v ∉ S, (S.filter (G.Adj v)).card ≤ 2) :
    ∃ x : V → Finset I, (∀ u ∈ S, (x u).card % 2 = 0) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (x u ∆ (x v ∆ c u v)).card = 2 * k) ∧
      ∀ v ∉ S, ∀ a ∈ S, G.Adj v a → ∀ b ∈ S, G.Adj v b →
        ((x a ∆ c v a) ∆ (x b ∆ c v b)).card ≤ 2 * k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hS
    · exact ⟨fun _ => ∅,by simp [he]⟩
    obtain ⟨i,hi,hdeg⟩ := hd S hS
    have hsub := erase_subset i S
    have hout' (v : V) (hv : v ∉ S.erase i) : ((S.erase i).filter (G.Adj v)).card ≤ 2 := by
      refine (card_le_card (filter_subset_filter _ hsub)).trans ?_
      by_cases h : v = i
      · exact h.symm ▸ hdeg
      exact hout v (fun h' => hv (mem_erase.mpr ⟨h,h'⟩))
    obtain ⟨x,hx,ha,hb⟩ := ih (S.erase i) (erase_ssubset hi) hout'
    let N := S.filter (G.Adj i)
    let F := univ.filter (G.Adj i) \ N
    have hnf : N.card + F.card ≤ 4 := by
      rw [Nat.add_comm,show F = univ.filter (G.Adj i) \ N from rfl,
        card_sdiff_add_card_eq_card (filter_subset_filter _ (subset_univ S))]
      exact hg i
    have hn' (u : V) (hu : u ∈ N) : u ∈ S.erase i :=
      mem_erase.mpr ⟨(mem_filter.mp hu).2.ne.symm,(mem_filter.mp hu).1⟩
    have future (v : V) : ∃ w : Finset I, w.card % 2 = 0 ∧
        (v ∈ F → ∀ u ∈ S.erase i, G.Adj v u → w = c v i ∆ (x u ∆ c v u)) := by
      by_cases h : v ∈ F
      · obtain ⟨hv,hv'⟩ := mem_sdiff.mp h
        have hadj := (mem_filter.mp hv).2
        have hvS : v ∉ S := fun h' => hv' (mem_filter.mpr ⟨h',hadj⟩)
        obtain ⟨w,hw,hw'⟩ :=
          next_comparison (c v) x (hout v hvS) hi hadj.symm (hc v) hx
        exact ⟨w,hw,fun _ => hw'⟩
      exact ⟨∅,by simp [h]⟩
    choose f hf hreq using future
    let g (u : V) := x u ∆ c i u
    have hA : (N.image g).card ≤ 2 := card_image_le.trans hdeg
    have ht : (N.image g).card + (F.image f).card ≤ 4 :=
      (Nat.add_le_add card_image_le card_image_le).trans hnf
    have hev (a) (ha' : a ∈ N.image g) : a.card % 2 = 0 := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
      exact xor_even (hx u (hn' u hu)) (hc i u (mem_filter.mp hu).2)
    have hev' (a) (ha' : a ∈ F.image f) : a.card % 2 = 0 := by
      obtain ⟨v,_,rfl⟩ := mem_image.mp ha'
      exact hf v
    have hlim : ∀ a ∈ N.image g, ∀ b ∈ N.image g, (a ∆ b).card ≤ 2 * k := by
      intro a ha' b hb'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb'
      exact hb i (not_mem_erase _ _) u (hn' u hu) (mem_filter.mp hu).2
        v (hn' v hv) (mem_filter.mp hv).2
    obtain ⟨w,hw,hN,hF⟩ := extend_word hn hA ht hev hev' hlim
    let y (v : V) := if v = i then w else x v
    have hy (u) (hu : u ≠ i) : y u = x u := if_neg hu
    have hi' : y i = w := if_pos rfl
    have new (u : V) (hu : u ∈ S) (h : G.Adj i u) :
        (y i ∆ (y u ∆ c i u)).card = 2 * k := by
      rw [hi',hy u h.ne.symm]
      exact hN (g u) (mem_image_of_mem _ (mem_filter.mpr ⟨hu,h⟩))
    refine ⟨y,?_,?_,?_⟩
    · intro u hu
      by_cases h : u = i
      · rwa [h,hi']
      rw [hy u h]
      exact hx u (mem_erase.mpr ⟨h,hu⟩)
    · intro u hu v hv h
      by_cases h₁ : u = i
      · subst u
        exact new v hv h
      by_cases h₂ : v = i
      · subst v
        rw [symmDiff_left_comm,hs u i h]
        exact new u hu h.symm
      rw [hy _ h₁,hy _ h₂]
      exact ha u (mem_erase.mpr ⟨h₁,hu⟩) v (mem_erase.mpr ⟨h₂,hv⟩) h
    intro v hv a hai hva b hbi hvb
    have bound (hvi : G.Adj v i) (u : V) (hu : u ∈ S) (hvu : G.Adj v u) :
        ((y i ∆ c v i) ∆ (y u ∆ c v u)).card ≤ 2 * k := by
      by_cases h : u = i
      · simp [h]
      have hfv : v ∈ F := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvi.symm⟩,
        fun h' => hv (mem_filter.mp h').1⟩
      have hfw := hF (f v) (mem_image_of_mem _ hfv)
      rw [hreq v hfv u (mem_erase.mpr ⟨h,hu⟩) hvu] at hfw
      rw [hi',hy u h,symmDiff_assoc]
      exact hfw
    by_cases h₁ : a = i
    · subst a
      exact bound hva b hbi hvb
    by_cases h₂ : b = i
    · subst b
      rw [symmDiff_comm]
      exact bound hvb a hai hva
    rw [hy _ h₁,hy _ h₂]
    exact hb v (fun h => hv (hsub h)) a (mem_erase.mpr ⟨h₁,hai⟩) hva
      b (mem_erase.mpr ⟨h₂,hbi⟩) hvb

/-- A prescribed even offset on each edge permits exact counts with the given multiplier. -/
theorem fixed_comparisons (hn : Fintype.card I = 3 * k)
    (hd : ∀ A : Finset V, A.Nonempty → ∃ i ∈ A, (A.filter (G.Adj i)).card ≤ 2)
    (hg : ∀ i, (univ.filter (G.Adj i)).card ≤ 4)
    (c : V → V → Finset I) (hc : ∀ v u, G.Adj v u → (c v u).card % 2 = 0)
    (hs : ∀ v u, G.Adj v u → c v u = c u v) :
    ∃ x : V → Finset I, (∀ u, (x u).card % 2 = 0) ∧
      ∀ u v, G.Adj u v → (x u ∆ x v ∆ c u v).card = 2 * k := by
  obtain ⟨x,hx,he,_⟩ := fill_words hn hd hg c hc hs univ (by simp)
  refine ⟨x,fun u => hx u (mem_univ _),fun u v h => ?_⟩
  rw [symmDiff_assoc]
  exact he u (mem_univ _) v (mem_univ _) h

#print axioms fixed_comparisons

end
end RailBridge.Signs
