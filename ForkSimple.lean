import ForkAtoms
import LiveRoot

/-!
# The remaining comparison on a simple atom

A contraction can leave loops in the edge index. Omit these edges in
the test. A failure requires a large contribution from short circuits
and from disjoint shores with circuits on both sides.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u t : V} {f : E} {r : Fin 4 → E}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ}

private theorem cyclic_failure (h4 : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (k s : Fin 4)
    (he : r k ∉ star g t) (hf : f ∈ star g t) (hw : ∀ d, 0 ≤ w d)
    (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v))
    (hc : ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p = star g t ∧
      ∃ z : Fin 4 → ℝ, z 1 + z 2 + z 3 ≤ 0 ∧ ∀ x, C t x = z (cutState (x ∘ p)))
    (h0 : C u = fun _ => 0) (γ : ℝ)
    (hfail : ∀ i x H, testRows g u r s i x H →
      0 < ∑ j, (rowExcess w C (x j) (H j) + γ * (2 - 3 * diff (x j (r k)) (x j f)))) :
    ∃ (L : Finset (Finset V)) (K : Finset (Finset E)),
      (L : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ A ∈ L, u ∉ A ∧ (border g A).card < 24 ∧
        (∃ X, Circuit g X ∧ vertices g X ⊆ A) ∧ (∃ X, Circuit g X ∧ vertices g X ⊆ Aᶜ)) ∧
      (K : Set (Finset E)).PairwiseDisjoint id ∧
      (∀ X ∈ K, Circuit g X ∧ X.card < 11) ∧
      let c := 11 * (∑ A ∈ L, (2 * min 11 A.card + 2 - (border g A).card)) +
        12 * (∑ X ∈ K, (11 - X.card))
      156 < c ∧ (f ∉ star g u → StarPrice (star g t) (C t) → 196 < c) ∧
      ∃ A B : Finset V, Disjoint A B ∧
        (u ∉ A ∧ Joins g univ A ∧ ∃ X, Circuit g X ∧ vertices g X ⊆ insert u A) ∧
        (u ∉ B ∧ Joins g univ B ∧ ∃ X, Circuit g X ∧ vertices g X ⊆ insert u B) ∧
        (border g A).card + (border g B).card ≤ 24 := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,ha,hA,hp,he'⟩ :
      ∃ a, ((a = u ∧ f ∉ star g u) ∨ (a ≠ u ∧ r k ≠ f ∧ f ∈ star g a)) ∧
        (∀ v, v ≠ a → StarPrice (star g v) (C v)) ∧
        (a ≠ u → ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p = star g a ∧
          ∃ z : Fin 4 → ℝ, z 1 + z 2 + z 3 ≤ 0 ∧ ∀ x, C a x = z (cutState (x ∘ p))) ∧
        (a = u ↔ f ∉ star g u ∧ StarPrice (star g t) (C t)) := by
    by_cases h : f ∉ star g u ∧ StarPrice (star g t) (C t)
    · refine ⟨u,.inl ⟨rfl,h.1⟩,fun v _ => ?_,by simp,iff_of_true rfl h⟩
      by_cases ht : v = t
      · exact ht.symm ▸ h.2
      exact hC v ht
    have ht : t ≠ u := fun h => he (h ▸ hi ▸ mem_image_of_mem r (mem_univ k))
    exact ⟨t,.inr ⟨ht,fun h' => he (h'.symm ▸ hf),hf⟩,hC,fun _ => hc,iff_of_false ht h⟩
  have hno : ¬ ∃ j y H, testRows g u r s j y H ∧
      (∑ i, if y i (r k) = y i f then 0 else 1 : ℕ) = 2 ∧
      (∑ i, rowExcess w C (y i) (H i)) ≤ 0 := by
    rintro ⟨i,x,H,ht,hd,hcost⟩
    have hd' : ∑ j, diff (x j (r k)) (x j f) = 2 := by
      simpa [diff] using congrArg (Nat.cast : ℕ → ℝ) hd
    have hh := hfail i x H ht
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,hd',sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    linarith
  have hbad := mt (fun h => cyclic_comparison h4 hg hl h6 u a h hr hi k s ha hw hA hp h0) hno
  obtain ⟨hnocuts,hbad⟩ := not_or.mp hbad
  push_neg at hbad
  obtain ⟨L,K,hL,hs,hK,hk,hlt⟩ := hbad
  refine ⟨L,K,hL,hs,hK,hk,by split at hlt <;> omega,?_,pair_of_failed_cuts hg hl hnocuts⟩
  intro h₁ h₂
  rw [if_pos (he'.mpr ⟨h₁,h₂⟩)] at hlt
  omega

/-- Only simple atoms with a large cyclic deficit require a comparison proof.
The smaller atom already passes every ordinary test at every root. -/
theorem atomic_prices_of_simple_comparison {n : ℕ}
    (h : ∀ {Y D : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
      (G : D → Y × Y), 4 ≤ Fintype.card Y → Fintype.card Y < n → Quartic G →
      (∀ e, (G e).1 ≠ (G e).2) → SixCuts G →
      ∀ u, AtomicPrices (Fintype.card Y) → RootedPrices G u →
      ∀ w : D → ℝ, (∀ d, 0 ≤ w d) → (∀ d ∈ star G u, w d = 0) →
      ∀ C : Y → (D → Bool) → ℝ, C u = (fun _ => 0) →
      ∀ r, Function.Injective r → univ.image r = star G u → ∀ k s t, t ≠ u →
      r k ∉ star G t → ∀ f ∈ star G t, (∀ j, j ≠ t → StarPrice (star G j) (C j)) →
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      ((γ = 1 ∧ f ∉ star G u ∧ StarPrice (star G t) (C t) ∧
        (s = 0 ∨ ∀ j, r k ∈ star G j → f ∉ star G j)) ∨
        (Fintype.card Y + 1 < n ∧ ∃ p : Fin 4 → D, Function.Injective p ∧
          univ.image p = star G t ∧ p 1 = f ∧ ∃ z : Fin 4 → ℝ,
          z 1 + z 2 + z 3 ≤ 0 ∧ z 0 + 2*z 3 ≤ 0 ∧ z 0 + 2*z 2 ≤ 3*(1-γ) ∧
          ∀ x, C t x = z (cutState (x ∘ p)))) →
      (∃ (L : Finset (Finset Y)) (K : Finset (Finset D)),
        (L : Set (Finset Y)).PairwiseDisjoint id ∧
        (∀ A ∈ L, u ∉ A ∧ (border G A).card < 24 ∧
          (∃ X, Circuit G X ∧ vertices G X ⊆ A) ∧ (∃ X, Circuit G X ∧ vertices G X ⊆ Aᶜ)) ∧
        (K : Set (Finset D)).PairwiseDisjoint id ∧
        (∀ X ∈ K, Circuit G X ∧ X.card < 11) ∧
        let c := 11 * (∑ A ∈ L, (2 * min 11 A.card + 2 - (border G A).card)) +
          12 * (∑ X ∈ K, (11 - X.card))
        156 < c ∧ (f ∉ star G u → StarPrice (star G t) (C t) → 196 < c) ∧
        ∃ A B : Finset Y, Disjoint A B ∧
          (u ∉ A ∧ Joins G univ A ∧ ∃ X, Circuit G X ∧ vertices G X ⊆ insert u A) ∧
          (u ∉ B ∧ Joins G univ B ∧ ∃ X, Circuit G X ∧ vertices G X ⊆ insert u B) ∧
          (border G A).card + (border G B).card ≤ 24) →
      ∃ i x H, testRows G u r s i x H ∧
        (∑ j, (rowExcess w C (x j) (H j) + γ * (2 - 3 * diff (x j (r k)) (x j f)))) ≤ 0) :
    AtomicPrices n := by
  classical
  apply atomic_prices_of_six_comparison
  intro Y D _ _ _ _ G h4 hn hg h6 u hat _ w hw hw0 C hu r hi he k s t ht hrt f hf hC γ hγ hγ' hc
  let B := {d : D // (G d).1 ≠ (G d).2}
  let F (d : B) := G d.val
  let W (d : B) := w d.val
  let Z (v : Y) (x : B → Bool) := C v (extendEdges G x)
  let a : B := ⟨f,nonloop_of_mem_star hf⟩
  have hF : Quartic F := trim_quartic hg
  have hl (e) : (F e).1 ≠ (F e).2 := e.property
  have h6' : SixCuts F := by
    intro S hS hT
    unfold F
    rw [boundary_trim]
    exact h6 S hS hT
  have hs (d : B) (v) : d ∈ star F v ↔ d.val ∈ star G v := by simp [star,F]
  have ha : a ∈ star F t := (hs a t).mpr hf
  obtain ⟨p,hp,hpi,hpr,hpc⟩ := trim_order hi he
  have hpt : p k ∉ star F t := fun h' => hrt (hpr k ▸ (hs _ t).mp h')
  have hZ (v : Y) (hv : v ≠ t) : StarPrice (star F v) (Z v) := (hC v hv).trim
  have h0 : Z u = fun _ => 0 := by simp [Z,hu]
  have hw' (d) : 0 ≤ W d := hw _
  have hc' : (γ = 1 ∧ a ∉ star F u ∧ StarPrice (star F t) (Z t) ∧
        (s = 0 ∨ ∀ j, p k ∈ star F j → a ∉ star F j)) ∨
      (Fintype.card Y + 1 < n ∧ ∃ b : Fin 4 → B, Function.Injective b ∧
        univ.image b = star F t ∧ b 1 = a ∧ ∃ z : Fin 4 → ℝ,
        z 1 + z 2 + z 3 ≤ 0 ∧ z 0 + 2*z 3 ≤ 0 ∧ z 0 + 2*z 2 ≤ 3*(1-γ) ∧
        ∀ x, Z t x = z (cutState (x ∘ b))) := by
    rcases hc with ⟨h1,h2,h3,h4⟩|⟨h1,b,hb,hb',hba,z,hz,hz',hz'',hc⟩
    · exact .inl ⟨h1,mt (hs _ _).mp h2,h3.trim,h4.imp_right fun h4 j hj =>
        mt (hs _ _).mp (h4 j (hpr k ▸ (hs _ _).mp hj))⟩
    obtain ⟨b',hi',hbi,hbb,hbc⟩ := trim_order hb hb'
    exact .inr ⟨h1,b',hi',hbi,Subtype.ext ((hbb 1).trans hba),z,hz,hz',hz'',
      fun x => by unfold Z; rw [hc,hbc]⟩
  haveI : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,x,H,hx,hcost⟩ : ∃ i x H, testRows F u p s i x H ∧
      (∑ j, (rowExcess W Z (x j) (H j) + γ * (2 - 3 * diff (x j (p k)) (x j a)))) ≤ 0 := by
    by_contra! hfail
    have hz : ∃ b : Fin 4 → B, Function.Injective b ∧ univ.image b = star F t ∧
        ∃ z : Fin 4 → ℝ, z 1 + z 2 + z 3 ≤ 0 ∧ ∀ x, Z t x = z (cutState (x ∘ b)) := by
      rcases hc' with ⟨_,_,⟨b,hb,hb',z,hz,heq⟩,_⟩|⟨_,b,hb,hb',_,z,hz,_,_,heq⟩
      · exact ⟨b,hb,hb',z,hz.1,heq⟩
      exact ⟨b,hb,hb',z,hz,heq⟩
    have hcy := cyclic_failure h4 hF hl h6' hp hpi k s hpt ha hw' hZ hz h0 γ hfail
    obtain ⟨i,x,H,hx,hcost⟩ := h F h4 hn hF hl h6' u hat (prices_of_atoms hat le_rfl hF u)
      W hw' (fun d hd => hw0 _ ((hs _ _).mp hd)) Z h0 p hp hpi k s t ht hpt a ha hZ
      γ hγ hγ' hc' hcy
    exact (not_le.mpr (hfail i x H hx)) hcost
  refine ⟨i,fun j => extendEdges G (x j),fun j => (H j).image Subtype.val,
    ⟨hx.1,fun j => parity_ext (hx.2.1 j),fun j b => ?_,fun j => by rw [hpc]; exact hx.2.2.2 j⟩,
    le_trans (sum_le_sum fun j _ => ?_) hcost⟩
  · intro y hy
    refine hx.2.2.1 j b y ?_
    intro d hd
    apply hy d.val
    rcases mem_union.mp hd with hd|hd
    · exact mem_union_left _ (by simpa [extendEdges,color,d.property] using hd)
    exact mem_union_right _ (mem_image_of_mem _ hd)
  have hsum := sum_le_sum_of_subset_of_nonneg
    (subset_univ ((univ : Finset B).image Subtype.val)) (f := w) (fun e _ _ => hw e)
  have he' : extendEdges G (x j) (r k) = x j (p k) := congrFun (hpc _) k
  have hf' : extendEdges G (x j) f = x j a := dif_pos (nonloop_of_mem_star hf)
  simp only [rowExcess,he',hf',sum_image Subtype.val_injective.injOn] at hsum ⊢
  exact add_le_add (sub_le_sub_left hsum _) le_rfl

#print axioms atomic_prices_of_simple_comparison
end
end RailBridge.Paired
