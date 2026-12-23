import MarkedAtoms
import JointFee
import PartitionCharge
import IncidenceFlow
import FirstTour

/-!
# The price to connect an edge set that can miss three vertices

With three or more parts, each nonsingleton part has six or more cut edges.
Each singleton consumes one unit of the reserve after division by two.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

theorem fiber_compl_two (f : V → V) (hn : 3 ≤ (univ.image f).card) (j : V) :
    2 ≤ (univ.filter fun v => f v = j)ᶜ.card := by
  let T := (univ.filter fun v => f v = j)ᶜ
  have hs : univ.image f ⊆ insert j (T.image f) := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    by_cases h : f v = j
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_image_of_mem _ (by simp [T,h])))
  have := (card_le_card hs).trans (card_insert_le _ _)
  have hsize := card_image_le (s := T) (f := f)
  change 2 ≤ T.card
  omega

theorem singleton_misses (hl : ∀ e, (g e).1 ≠ (g e).2) (P : Finset E) (f : V → V)
    (hP : ∀ e ∈ P, f (g e).1 = f (g e).2) (j v : V) (hv : f v = j)
    (hT : (univ.filter fun x => f x = j).card < 2) :
    star g v ∩ P = ∅ := by
  let T := univ.filter fun v => f v = j
  by_contra hne
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨hs',heP⟩ := mem_inter.mp he
  have ht' : f (g e).1 = f (g e).2 := hP e heP
  have he' : (g e).1 = v ∨ (g e).2 = v := by
    by_contra hn
    simp [star,(not_or.mp hn).1,(not_or.mp hn).2] at hs'
  have hev : f (g e).1 = j := by
    rcases he' with h|h
    · rwa [h]
    rw [ht',h,hv]
  have hsub : {(g e).1,(g e).2} ⊆ T :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,hev⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,ht'.symm.trans hev⟩))
  exact (not_le.mpr hT) ((card_pair (hl e)).symm.trans_le (card_le_card hsub))

private theorem partition_three {P Q : Finset E}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hg : Quartic g) (hs : SixCuts g)
    (hd : (univ.filter fun v => (star g v ∩ P).card = 0).card ≤ 3) (f : V → V)
    (hf : ∀ e, e ∈ P ∨ e ∉ Q → f (g e).1 = f (g e).2) :
    3 * ((univ.image f).card - 1) ≤ (Q \ P).card := by
  by_cases hm : (univ.image f).card ≤ 1
  · simp [Nat.sub_eq_zero_of_le hm]
  have hP (e : E) (he : e ∈ P) : f (g e).1 = f (g e).2 := hf e (.inl he)
  have hcross : (univ.filter fun e => f (g e).1 ≠ f (g e).2) ⊆ Q \ P := by
    intro e he
    obtain ⟨_, hne⟩ := mem_filter.mp he
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    ·
      by_contra heQ
      exact hne (hf e (.inr heQ))
    · exact fun heP => hne (hP e heP)
  have hcard := card_le_card hcross
  have hc (j : V) (v w : V) (hv : f v = j) (hw : f w ≠ j) :
      4 ≤ (univ.filter fun e =>
        decide (f (g e).1 = j) ≠ decide (f (g e).2 = j)).card := by
    have hn : PathSubtour.Nonconstant (fun x => decide (f x = j)) :=
      ⟨v,w,by simp [hv,hw]⟩
    simpa only [boundary,card_filter,ne_eq,jump,ite_not] using hg.cuts _ hn
  by_cases ht : (univ.image f).card < 3
  · have hp := partition_edges g f 4 (fun _ => 0) (by
      intro j hj hw
      obtain ⟨v,_,hv⟩ := mem_image.mp hj
      obtain ⟨w,hw⟩ := hw
      exact le_add_right (hc j v w hv hw)) (by omega)
    simp only [sum_const_zero, add_zero] at hp
    omega
  let a (v : V) := if (star g v ∩ P).card = 0 then 2 else 0
  have hcut : ∀ j ∈ univ.image f, (∃ i, f i ≠ j) →
      6 ≤ (univ.filter fun e =>
        decide (f (g e).1 = j) ≠ decide (f (g e).2 = j)).card +
        ∑ v ∈ univ.filter (fun v => f v = j), a v := by
    intro j hj hw
    obtain ⟨v,_,hv⟩ := mem_image.mp hj
    obtain ⟨w,hw⟩ := hw
    let T := univ.filter fun v => f v = j
    by_cases hT : 2 ≤ T.card
    · have h6 := hs T hT (fiber_compl_two f (by omega) j)
      rw [← card_border_eq_boundary] at h6
      exact le_add_right (by simpa [T,border] using h6)
    have hvT : v ∈ T := mem_filter.mpr ⟨mem_univ _,hv⟩
    have hz := singleton_misses hl P f hP j v hv (lt_of_not_ge hT)
    have hsum : 2 ≤ ∑ v ∈ T, a v :=
      (show 2 = a v by simp [a,hz]).trans_le
        (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hvT)
    exact (show 6 = 4 + 2 from rfl).trans_le (Nat.add_le_add (hc j v w hv hw) hsum)
  have hpart := partition_edges g f 6 a hcut (lt_of_not_ge hm)
  have ha : (∑ v, a v) ≤ 6 := by
    simp only [a,← sum_filter,sum_const,smul_eq_mul]
    omega
  omega

/-- Connect the given edges for at most one third of the price of the other edges. -/
theorem weighted_search_join [Nontrivial V]
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hg : Quartic g) (hs : SixCuts g)
    (P : Finset E) (hd : (univ.filter fun v => (star g v ∩ P).card = 0).card ≤ 3)
    (W : E → ℝ) (hW : ∀ e, 0 ≤ W e) :
    ∃ A : Finset E, P ⊆ A ∧ Connected g A ∧
      2 * (∑ e ∈ A \ P, W e) ≤ ∑ e ∈ Aᶜ, W e := by
  let ends : Unit → E → V × V := fun _ => g
  let S : Unit → Finset E := fun _ => P
  let p : Unit → ℝ := fun _ => 3
  let b : E → ℝ := fun e => if e ∈ P then 0 else 1
  have hpb : PartitionBounds ends S p b := by
    intro Q f hf
    have hn := partition_three (g := g) (P := P) (Q := Q) hl hg hs hd (f ())
      (fun e he => hf () e he)
    have hn' : (3 : ℝ) * (((univ.image (f ())).card - 1 : ℕ) : ℝ) ≤
        ((Q \ P).card : ℝ) := by exact_mod_cast hn
    have hbQ : (∑ e ∈ Q, b e) = ((Q \ P).card : ℝ) := by
      calc
        (∑ e ∈ Q, b e) = ∑ e ∈ Q, if e ∉ P then (1 : ℝ) else 0 := by
          apply sum_congr rfl
          intro e _
          simp [b]
        _ = ((Q.filter fun e => e ∉ P).card : ℝ) := by rw [sum_boole]
        _ = ((Q \ P).card : ℝ) := by congr 2; ext; simp
    rw [hbQ]
    rw [Fintype.sum_unique]
    change (3 : ℝ) * (((univ.image (f ())).card - 1 : ℕ) : ℝ) ≤
      ((Q \ P).card : ℝ)
    exact hn'
  have hall : Connected g univ := connected_of_four_cuts hg.cuts
  obtain ⟨F, hF, hcost⟩ := joint_fee (ends := ends) (S := S) (p := p) (b := b)
    (fun _ => hall) (fun _ => by norm_num) hpb W hW
  let R := F () \ P
  let A := P ∪ R
  have hconn : Connected g A := by
    have heq : P ∪ F () = A := by
      ext e
      simp [A, R]
    simpa [ends, S, heq] using hF ()
  have hcostF : 3 * (∑ e ∈ F (), W e) ≤ ∑ e ∈ Pᶜ, W e := by
    have hright : (∑ e, b e * W e) = ∑ e ∈ Pᶜ, W e := by
      calc
        (∑ e, b e * W e) = ∑ e ∈ univ, if e ∉ P then W e else 0 := by
          apply sum_congr rfl
          intro e _
          simp [b]
        _ = ∑ e ∈ univ.filter (fun e => e ∉ P), W e := by rw [sum_filter]
        _ = ∑ e ∈ Pᶜ, W e := by congr 2; ext; simp
    rw [hright] at hcost
    simpa [p] using hcost
  have hcostR : 3 * (∑ e ∈ R, W e) ≤ ∑ e ∈ Pᶜ, W e := by
    refine (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3)).trans hcostF
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ => hW e)
  have hsplit : Pᶜ = R ∪ Aᶜ := by
    ext e
    simp only [mem_compl, mem_union, A, R, mem_sdiff]
    tauto
  have hdisj : Disjoint R Aᶜ := by
    rw [disjoint_left]
    intro e heR heA
    exact (mem_compl.mp heA) (mem_union_right P heR)
  have hsum : (∑ e ∈ Pᶜ, W e) = (∑ e ∈ R, W e) + ∑ e ∈ Aᶜ, W e := by
    rw [hsplit, sum_union hdisj]
  have hAP : A \ P = R := by
    apply Subset.antisymm
    · intro e he
      obtain ⟨heA, heP⟩ := mem_sdiff.mp he
      rcases mem_union.mp heA with heP' | heR
      · exact (heP heP').elim
      · exact heR
    · intro e heR
      exact mem_sdiff.mpr ⟨mem_union_right P heR, (mem_sdiff.mp heR).2⟩
  refine ⟨A, subset_union_left, hconn, ?_⟩
  rw [hAP]
  rw [hsum] at hcostR
  linarith

#print axioms weighted_search_join

end
end RailBridge.Paired
