import ThetaFrame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The crossing weight in this file counts each edge in two directions.
A cut of weight less than four has a majority color in each part.
Small sets of cliques then control the number of path ends of a different color.
-/

namespace ThetaFrame
open Finset

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  {σ : H × I → H × I} {B : ℕ}

theorem Wide.common_color (h : Wide B σ) (f : H × I → Bool)
    (hc : (changes σ f).card < 4)
    (g : H → Bool) (hg : (univ.filter fun x => f x ≠ g x.1).card ≤ B) :
    ∃ b : Bool, (univ.filter fun x => f x ≠ b).card ≤ B := by
  let A := univ.filter fun v => g v = true
  let S := univ.filter fun x => f x ≠ g x.1
  have hsub : outside σ A ⊆ S ∪ S.image σ ∪ changes σ f := by
    intro x hx
    simp only [outside, A, mem_filter, mem_product, mem_univ, true_and, and_true] at hx
    by_cases xbad : x ∈ S
    · exact mem_union_left _ (mem_union_left _ xbad)
    by_cases ybad : σ x ∈ S
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,ybad,h.inv x⟩))
    simp only [S,mem_filter,mem_univ,true_and,not_not] at xbad ybad
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    rw [xbad,ybad,hx.1]
    exact Ne.symm hx.2
  have hbound : (outside σ A).card < 2*B+4 := by
    have h1 := card_le_card hsub
    have h2 := card_union_le (S ∪ S.image σ) (changes σ f)
    have h3 := card_union_le S (S.image σ)
    have h4 : (S.image σ).card ≤ S.card := card_image_le
    change S.card ≤ B at hg
    omega
  by_cases hA : A.Nonempty
  · have hu : A = univ := by
      by_contra hne
      exact (not_le_of_gt hbound) (h.large A hA hne)
    have hall (v : H) : g v = true :=
      (mem_filter.mp (show v ∈ A by rw [hu]; exact mem_univ _)).2
    exact ⟨true,by simpa only [hall] using hg⟩
  · have hall (v : H) : g v = false :=
      Bool.eq_false_iff.mpr fun hv => hA ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    exact ⟨false,by simpa only [hall] using hg⟩

private theorem pair_count (h : Wide B σ) (f : H × I → Bool) (b : Bool) :
    let S := univ.filter fun x => f x ≠ b
    let A := S.image Prod.fst
    2*S.card ≤ (changes σ f).card + 2*(inside σ A).card + 2*(oddTips σ f b).card := by
  intro S A
  let T := S.filter fun x => σ x ∉ S
  have hdisj : Disjoint T (T.image σ) := by
    rw [disjoint_left]
    intro x hx hxi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hxi
    exact (mem_filter.mp hz).2 (mem_filter.mp hx).1
  have hsub : T ∪ T.image σ ⊆ changes σ f := by
    have hne (x) (hx : x ∈ T) : f x ≠ f (σ x) := by
      obtain ⟨hbad,hgood⟩ := mem_filter.mp hx
      exact fun he => hgood (mem_filter.mpr ⟨mem_univ _,he ▸ (mem_filter.mp hbad).2⟩)
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with ht|ht
    · exact hne x ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    rw [h.inv z]
    exact Ne.symm (hne z hz)
  have hct := card_le_card hsub
  rw [card_union_of_disjoint hdisj,card_image_of_injective _ h.inv.injective] at hct
  have hcover : S ⊆ T ∪ inside σ A ∪ oddTips σ f b := by
    intro x hx
    by_cases he : σ x = x
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,he⟩,(mem_filter.mp hx).2⟩)
    refine mem_union_left _ ?_
    by_cases hy : σ x ∈ S
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_image_of_mem Prod.fst hx,mem_univ _⟩,he,mem_image_of_mem Prod.fst hy⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,hy⟩)
  have h1 := card_le_card hcover
  have h2 := card_union_le (T ∪ inside σ A) (oddTips σ f b)
  have h3 := card_union_le T (inside σ A)
  omega

omit [DecidableEq I] in
private theorem clique_count (f : H × I → Bool) (b : Bool) (y : H → ℝ)
    (hn : ∀ v, 0 ≤ y v)
    (hs : ∀ v c, (univ.filter fun i => f (v,i) ≠ c).card = 1 → 2 ≤ y v) :
    let S := univ.filter fun x => f x ≠ b
    let A := S.image Prod.fst
    4 * (A.card : ℝ) ≤ 2 * (S.card : ℝ) + ∑ v, y v := by
  intro S A
  have he : S.card = ∑ v ∈ A, (univ.filter fun i => f (v,i) ≠ b).card := by
    have map : Set.MapsTo Prod.fst (S : Set (H × I)) (A : Set H) :=
      fun _ hx => mem_image_of_mem _ hx
    rw [card_eq_sum_card_fiberwise map]
    refine sum_congr rfl fun v _ => ?_
    symm
    refine card_bij (fun i _ => (v,i)) ?_ ?_ ?_
    · intro i hi
      simp [S,(mem_filter.mp hi).2]
    · exact fun _ _ _ _ h => (Prod.mk.inj h).2
    · rintro ⟨u,i⟩ h
      simp only [S,mem_filter,mem_univ,true_and] at h
      rcases h with ⟨hi,rfl⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  calc
    4 * (A.card : ℝ) = ∑ _v ∈ A, (4:ℝ) := by simp [mul_comm]
    _ ≤ ∑ v ∈ A, (2 * ((univ.filter fun i => f (v,i) ≠ b).card : ℝ) + y v) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨⟨u,i⟩,hi,rfl⟩ := mem_image.mp hv
      let N := (univ.filter fun j => f (u,j) ≠ b).card
      have hp : 0 < N := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩⟩
      change (4:ℝ) ≤ 2 * N + y u
      by_cases h1 : N = 1
      · rw [h1,Nat.cast_one]
        linarith [hs u b h1]
      have ht : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      linarith [hn u]
    _ ≤ _ := by
      rw [he,Nat.cast_sum,sum_add_distrib,mul_sum]
      exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun v _ _ => hn v)) _

/-- The cut cost bounds the number of path ends of a different color.
The second bound counts the cost of a nonempty change of color. -/
theorem Wide.side (h : Wide B σ) (f : H × I → Bool) (y : H → ℝ)
    (hn : ∀ v, 0 ≤ y v)
    (hs : ∀ v c, (univ.filter fun i => f (v,i) ≠ c).card = 1 → 2 ≤ y v)
    (ha : ∃ b, ((univ.filter fun x => f x ≠ b).image Prod.fst).card ≤ B) :
    ∃ b, 2 * ((oddTips σ f b).card : ℝ) ≤ ((changes σ f).card : ℝ) + ∑ v, y v ∧
      ((∃ x, f x ≠ b) → 4 ≤ ((changes σ f).card : ℝ) + ∑ v, y v +
        2 * ((oddTips σ f b).card : ℝ)) := by
  obtain ⟨b,hb⟩ := ha
  have h0 : 0 ≤ ∑ v, y v := sum_nonneg fun v _ => hn v
  refine ⟨b,?_⟩
  let S := univ.filter fun x => f x ≠ b
  let A := S.image Prod.fst
  by_cases hem : ∃ x, f x ≠ b
  · have hne : A.Nonempty := by
      obtain ⟨x,hx⟩ := hem
      exact ⟨_,mem_image_of_mem Prod.fst (mem_filter.mpr ⟨mem_univ x,hx⟩)⟩
    have hle : A.card ≤ B := hb
    obtain ⟨ha',hb'⟩ := h.small A hne hle
    have hsub : oddTips σ f b ⊆ tips σ A := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem Prod.fst (mem_filter.mpr ⟨mem_univ x,h2⟩),mem_univ _⟩,
        (mem_filter.mp h1).2⟩
    have hu := card_le_card hsub
    have hpc : 2*(S.card : ℝ) ≤ ((changes σ f).card : ℝ) +
        2*(inside σ A).card + 2*(oddTips σ f b).card := by
      exact_mod_cast (pair_count h f b)
    have hic : ((inside σ A).card : ℝ) + 2 ≤ 2*A.card := by exact_mod_cast ha'
    have hit : ((inside σ A).card : ℝ) + 2*(oddTips σ f b).card ≤ 2*A.card := by
      exact_mod_cast (show (inside σ A).card + 2 * (oddTips σ f b).card ≤ 2*A.card by omega)
    have hcl : 4*(A.card : ℝ) ≤ 2*S.card + ∑ v, y v := clique_count f b y hn hs
    exact ⟨by linarith, fun _ => by linarith⟩
  · have he : oddTips σ f b = ∅ :=
      eq_empty_iff_forall_not_mem.mpr fun x hx => hem ⟨x,(mem_filter.mp hx).2⟩
    rw [he,card_empty,Nat.cast_zero,mul_zero]
    exact ⟨add_nonneg (Nat.cast_nonneg _) h0,fun hw => (hem hw).elim⟩

#print axioms Wide.side

/-- The number of paths with ends of different colors. -/
def railChanges (σ : H × I → H × I) (f g : H × I → Bool) :=
  (tips σ univ).filter fun x => f x ≠ g x

private theorem tip_count (σ : H × I → H × I) (f g : H × I → Bool) (a b : Bool) :
    let r := (railChanges σ f g).card
    let p := (oddTips σ f a).card
    let q := (oddTips σ g b).card
    (a = b → p ≤ r + q ∧ q ≤ r + p) ∧
    (a ≠ b → (tips σ univ).card ≤ p + q + r) := by
  intro r p q
  constructor
  · rintro rfl
    constructor
    · apply le_trans _ (card_union_le (railChanges σ f g) (oddTips σ g a))
      apply card_le_card
      intro x hx
      obtain ⟨ht,hx'⟩ := mem_filter.mp hx
      by_cases he : f x = g x
      · exact mem_union_right _ (mem_filter.mpr ⟨ht,he ▸ hx'⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨ht,he⟩)
    · apply le_trans _ (card_union_le (railChanges σ f g) (oddTips σ f a))
      apply card_le_card
      intro x hx
      obtain ⟨ht,hx'⟩ := mem_filter.mp hx
      by_cases he : f x = g x
      · exact mem_union_right _ (mem_filter.mpr ⟨ht,he.symm ▸ hx'⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨ht,he⟩)
  · intro hne
    have hsub : tips σ univ ⊆ oddTips σ f a ∪ oddTips σ g b ∪ railChanges σ f g := by
      intro x hx
      by_cases hf : f x = a
      · by_cases hg : g x = b
        · exact mem_union_right _ (mem_filter.mpr ⟨hx,by rw [hf,hg]; exact hne⟩)
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hg⟩))
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hf⟩))
    apply (card_le_card hsub).trans
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

/-- The missing color on one side forces two crossings on the complete graph. -/
theorem Wide.two (h : Wide B σ) (f : Bool → H × I → Bool) (y : Bool → H → ℝ)
    (hn : ∀ z v, 0 ≤ y z v)
    (hs : ∀ z v c, (univ.filter fun i => f z (v,i) ≠ c).card = 1 → 2 ≤ y z v)
    (ha : ∀ z, (changes σ (f z)).card < 4 → (∑ v, y z v) < 4 →
        ∃ b, ((univ.filter fun x => f z x ≠ b).image Prod.fst).card ≤ B)
    (hne : ∃ z w x y', f z x ≠ f w y') :
    4 ≤ (((changes σ (f false)).card : ℝ) + ∑ v, y false v) +
      (((changes σ (f true)).card : ℝ) + ∑ v, y true v) +
      2 * (railChanges σ (f false) (f true)).card := by
  let P (z) := ((changes σ (f z)).card : ℝ) + ∑ v, y z v
  let R := (railChanges σ (f false) (f true)).card
  have hp (z) : 0 ≤ P z := add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun v _ => hn z v)
  have hr : (0:ℝ) ≤ R := Nat.cast_nonneg _
  change 4 ≤ P false + P true + 2*(R:ℝ)
  by_contra! hlt
  have low (z) : P z < 4 := by
    cases z <;> linarith [hp true,hp false]
  have one (z) :
      ∃ a, 2 * ((oddTips σ (f z) a).card : ℝ) ≤ P z ∧
        ((∃ x, f z x ≠ a) → 4 ≤ P z + 2 * ((oddTips σ (f z) a).card : ℝ)) := by
    apply h.side _ _ (hn z) (hs z)
    apply ha
    · have hlt' : ((changes σ (f z)).card : ℝ) < 4 :=
        lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg fun v _ => hn z v)) (low z)
      exact_mod_cast hlt'
    · exact lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg _)) (low z)
  obtain ⟨a,hp0,hs0⟩ := one false
  obtain ⟨b,hp1,hs1⟩ := one true
  obtain ⟨hsame,hdiff⟩ := tip_count σ (f false) (f true) a b
  let p := (oddTips σ (f false) a).card
  let q := (oddTips σ (f true) b).card
  by_cases hab : a = b
  · have hx : (p : ℝ) ≤ R + (q : ℝ) := by exact_mod_cast (hsame hab).1
    have hy : (q : ℝ) ≤ R + (p : ℝ) := by exact_mod_cast (hsame hab).2
    by_cases hf : ∃ x, f false x ≠ a
    · linarith [hs0 hf]
    by_cases hg : ∃ x, f true x ≠ b
    · linarith [hs1 hg]
    have hconst (z x) : f z x = a := by
      cases z
      · exact by_contra fun h' => hf ⟨x,h'⟩
      · rw [hab]
        exact by_contra fun h' => hg ⟨x,h'⟩
    obtain ⟨z,w,x,y',hne'⟩ := hne
    exact hne' ((hconst z x).trans (hconst w y').symm)
  · have h3 : (3:ℝ) ≤ (p:ℝ) + q + R := by
      have ht := hdiff hab
      rw [h.three] at ht
      exact_mod_cast ht
    linarith

#print axioms Wide.two

end ThetaFrame
