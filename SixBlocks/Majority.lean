import SixBlocks.Separation
import TripleLines.Passage

/-!
# Projection of a cut to a six-port block

The majority bit at the six pins costs at most the internal boundary.
A split with four or fewer internal edges differs from that bit
at only one city.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A : Finset V}

omit [DecidableEq E] in
private theorem port_count (g : E → V × V) (S : Finset V)
    (hb : (border g S).card = 6) (f : V → Bool) :
    ∃ b : Bool, ((border g S).filter fun e => f (pin g S e) ≠ b).card ≤ 3 := by
  let T := border g S
  have hc := filter_card_add_filter_neg_card_eq_card (s := T) (fun e => f (pin g S e) = true)
  by_cases h : (T.filter fun e => f (pin g S e) = true).card ≤ 3
  · exact ⟨false,by simpa [T] using h⟩
  refine ⟨true,?_⟩
  change (T.filter fun e => ¬ f (pin g S e) = true).card ≤ 3
  change T.card = 6 at hb
  omega

theorem Separated.majority (hs : Separated g S) (hd : ∀ v, (star g v).card = 4)
    (hb : (border g S).card = 6) (f : V → Bool) :
    ∃ b : Bool,
      let M := (border g S).filter fun e => f (pin g S e) ≠ b
      let A := S.filter fun v => f v ≠ b
      let d := (inside g S ∩ changes g f).card
      M.card ≤ d ∧ (A.Nonempty → 3 ≤ d) ∧ (d ≤ 4 → 3 * A.card ≤ d) := by
  obtain ⟨b,hb'⟩ := port_count g S hb f
  refine ⟨b,?_⟩
  let M := (border g S).filter fun e => f (pin g S e) ≠ b
  let A := S.filter fun v => f v ≠ b
  let d := (inside g S ∩ changes g f).card
  have ha : A ⊆ S := filter_subset _ _
  have hw : across g S A = inside g S ∩ changes g f := by
    ext e
    by_cases hi : e ∈ inside g S
    · obtain ⟨hx,hy⟩ := mem_inside.mp hi
      simp only [across,mem_inter,hi,true_and,mem_border,A,mem_filter,hx,hy,changes,mem_univ]
      cases b <;> cases f (g e).1 <;> cases f (g e).2 <;> decide
    simp [across,hi]
  have hm : M = border g S ∩ contacts g A := by
    ext e
    by_cases he : e ∈ border g S
    · simp [M,he,pin_contact he ha,A,pin_mem he]
    simp [he,M]
  have hm' : (border g S \ M) = border g S ∩ contacts g (S \ A) := by
    ext e
    by_cases he : e ∈ border g S
    · simp [M,he,pin_contact he (show S \ A ⊆ S from sdiff_subset),A,pin_mem he]
    simp [he,M]
  have hthree : 3 ≤ (border g S ∩ contacts g (S \ A)).card := by
    rw [← hm',card_sdiff (show M ⊆ border g S from filter_subset _ _),hb]
    change M.card ≤ 3 at hb'
    omega
  have hn : A ≠ S := fun h => by simp [h,contacts] at hthree
  change M.card ≤ d ∧ (A.Nonempty → 3 ≤ d) ∧ (d ≤ 4 → 3 * A.card ≤ d)
  rcases A.eq_empty_or_nonempty with h|h
  · simp [hm,h,contacts]
  have hlow : 3 ≤ d := by simpa only [hw] using hs.three ha h hn
  refine ⟨hb'.trans hlow,fun _ => hlow,fun hd' => ?_⟩
  have hsmall := hs.size ha
  rw [hw] at hsmall
  have h1 : 1 ≤ (S \ A).card :=
    card_pos.mpr (sdiff_nonempty.mpr (fun h' => hn (Subset.antisymm ha h')))
  have h2 : 2 ≤ (S \ A).card := by
    by_contra! hlt
    obtain ⟨w,hw'⟩ := card_eq_one.mp (show (S \ A).card = 1 by omega)
    have ht := split_border g (A := S \ A) (S := S) sdiff_subset
    have he : border g (S \ A) = star g w := by
      rw [hw']
      ext e
      simp [Paired.star]
    rw [he,hd,across_flip,hw] at ht
    unfold d at hlow
    omega
  have hn' := h.ne_empty
  have hn'' : S \ A ≠ ∅ := card_pos.mp h1 |>.ne_empty
  unfold d at hd' hlow ⊢
  rcases hsmall with h|h|h|h|h <;> first | exact (hn' h).elim | exact (hn'' h).elim | omega

#print axioms Separated.majority

end
end RailBridge.SixBlock
