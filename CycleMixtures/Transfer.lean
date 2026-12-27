import CycleMixtures.Witness
import TripleLines.Passage

/-!
# Extension by vertices of weight zero

No cut loses edges after restriction to the initial vertices.
A nonempty constant region in either row contains an entire initial component.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V W E F : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    {g : E → V × V} {h : F → (V ⊕ W) × (V ⊕ W)} {a b : ℝ}

theorem weight_sum (w : V → ℝ) (S : Finset (V ⊕ W)) :
    ∑ v ∈ S, Sum.elim w (fun _ => 0) v =
      ∑ u ∈ univ.filter (fun u : V => Sum.inl u ∈ S), w u := by
  have h : univ.filter (fun v => v ∈ S) = S := by ext; simp
  conv_lhs => rw [← h,sum_filter]
  rw [Fintype.sum_sum_type]
  simp [sum_filter]

omit [DecidableEq E] [DecidableEq F] in
theorem Fits.transfer {w : V → ℝ} {cap : ℝ} (hfit : Fits g w cap a b)
    (he : EvenState g univ) (hq : Quartic h) (ha : 0 ≤ a) (ha' : a ≤ 1) (hab : a ≤ 4 * b)
    (hcut : ∀ f : V ⊕ W → Bool, (changes g (f ∘ Sum.inl)).card ≤ (changes h f).card) :
    Fits h (Sum.elim w (fun _ => 0)) cap a b := by
  intro S hn hne k hk
  let T := univ.filter fun v : V => Sum.inl v ∈ S
  have hb : 0 ≤ b := by linarith
  have ho : 2 ≤ k := by
    obtain ⟨y,hy⟩ := hn
    obtain ⟨z,hz⟩ := not_forall.mp (fun h => hne (eq_univ_of_forall h))
    have hc := hq.cuts (fun v => decide (v ∈ S)) ⟨y,z,by simp [hy,hz]⟩
    rw [card_border_boundary] at hk
    omega
  rw [weight_sum,weight_sum,show (univ.filter fun v : V => Sum.inl v ∈ univ \ S) =
    univ \ T by ext; simp [T]]
  change 2 * a * (1 / (2 : ℝ)^k) + (1-a) * min cap
    (min (∑ v ∈ T, w v) (∑ v ∈ univ \ T, w v)) ≤ b*k
  by_cases ht : T.Nonempty ∧ T ≠ univ
  · obtain ⟨m,hm⟩ := even_border he T
    rw [← two_mul] at hm
    have hc : (border g T).card ≤ (border h S).card := by
      simpa [T,changes,Function.comp_def,border] using hcut (fun x => decide (x ∈ S))
    have hmk : m ≤ k := by omega
    have hp := one_div_le_one_div_of_le (pow_pos (by norm_num : (0:ℝ) < 2) m)
      (pow_le_pow_right₀ (by norm_num) hmk)
    exact (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*a)) le_rfl).trans
      ((hfit T ht.1 ht.2 m hm).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hmk) hb))
  have hp := one_div_le_one_div_of_le (pow_pos (by norm_num : (0:ℝ) < 2) 2)
    (pow_le_pow_right₀ (by norm_num) ho)
  have hv : 2*a * (1/(2:ℝ)^k) ≤ b*k := by
    have ht' := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ k by exact_mod_cast ho) hb
    linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*a)]
  have hz : T = ∅ ∨ T = univ := by
    by_cases h1 : T = ∅
    · exact .inl h1
    · exact .inr (not_not.mp fun h2 => ht ⟨nonempty_iff_ne_empty.mpr h1,h2⟩)
  refine (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha')
    (le_trans (min_le_right _ _) ?_))).trans hv
  rcases hz with h0|h0
  · rw [h0,sum_empty]; exact min_le_left _ _
  · rw [h0,sdiff_self]; exact (min_le_right _ _).trans (by simp)

theorem Covers.transfer [Nonempty V] {X : Finset E} {Y : Finset F} {w : V → ℝ}
    (hw : Covers g X w)
    (hlabel : ∀ f : V ⊕ W → Bool, Flat h Y f →
      Flat g X (f ∘ Sum.inl) ∧ deficit (f ∘ Sum.inl) = deficit f) :
    Covers h Y (Sum.elim w (fun _ => 0)) := by
  refine ⟨fun z => ?_, fun S hs => ?_⟩
  · cases z
    · exact hw.1 _
    · exact le_rfl
  obtain ⟨hn,_,_,hd⟩ := mem_clusters.mp hs
  rw [across_full] at hd
  let f (z : V ⊕ W) := decide (z ∈ S)
  have hf : Flat h Y f := by
    intro e he
    have hc : (h e).1 ∈ S ↔ (h e).2 ∈ S := by
      by_contra hn'
      exact disjoint_left.mp hd he (mem_border.mpr hn')
    simp [f,hc]
  obtain ⟨hf',hz⟩ := hlabel f hf
  have he : ∃ v : V, Sum.inl v ∈ S := by
    by_contra! hn'
    have h0 : f ∘ Sum.inl = fun _ : V => false := by ext; simp [f,hn']
    obtain ⟨u,hu⟩ := hn
    let v := Classical.arbitrary V
    have h1 : 1 < (univ.image f).card := one_lt_card.mpr
      ⟨_,mem_image_of_mem f (mem_univ u),_,mem_image_of_mem f (mem_univ (.inl v)),
        by simp [f,hu,hn']⟩
    rw [h0,deficit,deficit] at hz
    have hi : (univ.image (fun _ : V => false)).card ≤ 1 :=
      card_le_one.mpr (by simp)
    change (univ.image (fun _ : V => false)).card - 1 = (univ.image f).card - 1 at hz
    omega
  obtain ⟨v,hv⟩ := he
  rw [weight_sum]
  let P := clusters g X univ
  refine (hw.2 _ (P.part_mem.mpr (mem_univ v))).trans
    (sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => hw.1 u)
  intro u hu
  have hr := (mem_part.mp hu).2.2 (f ∘ Sum.inl) (fun e he => hf' e (mem_inter.mp he).1)
  exact mem_filter.mpr ⟨mem_univ _,by simpa [f,hv] using hr⟩

#print axioms Fits.transfer
#print axioms Covers.transfer

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
/-- The original vertices still supply all the weight outside each part. -/
theorem Credit.transfer {X : Finset E} {Y : Finset F} {w : V → ℝ} {d : Finset V → ℝ}
    (hd : Credit g X w d)
    (hlabel : ∀ f : V ⊕ W → Bool, Flat h Y f → Flat g X (f ∘ Sum.inl)) :
    Credit h Y (Sum.elim w (fun _ => 0))
      (fun B => d (univ.filter fun v => Sum.inl v ∈ B)) := by
  intro B
  let B' := univ.filter fun v : V => Sum.inl v ∈ B
  refine ⟨(hd B').1,fun A hsub hA => ?_⟩
  let A' := univ.filter fun v : V => Sum.inl v ∈ A
  have hsub' : B' ⊆ A' := fun v hv =>
    mem_filter.mpr ⟨mem_univ _,hsub (mem_filter.mp hv).2⟩
  let f (z : V ⊕ W) := decide (z ∈ A)
  have hf : Flat h Y f := fun e he => by simp [f,hA e he]
  have hg : ∀ e ∈ X, (g e).1 ∈ A' ↔ (g e).2 ∈ A' :=
    fun e he => by simpa [A',f] using hlabel f hf e he
  rw [weight_sum,show (univ.filter fun v : V => Sum.inl v ∈ A \ B) = A' \ B' by
    ext; simp [A',B']]
  exact (hd B').2 A' hsub' hg

#print axioms Credit.transfer

end
end RailBridge.CycleMixture
