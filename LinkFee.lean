import MixedLocal
import SignedCharges

/-!
# The width of the graph of pairs

Give a unit charge to three of the root edges.
Each cut in the graph of pairs has width at least three with these charges.
Three sets of links suffice for connectivity. Each link occurs at most twice.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A B S : Finset V}

private theorem border_site (hd' : Disjoint A B) (h : ∀ a ∈ A, ∀ b ∈ B, Disjoint (star g a) (star g b))
    (hs : S = (A ∪ B)ᶜ) {e : E} (he : e ∈ border g A) :
    e ∈ S.biUnion (star g) ∧ e ∉ border g B := by
  let u := (g e).1
  let v := (g e).2
  have hn : u ≠ v := fun h => (mem_border.mp he) (by change u ∈ A ↔ v ∈ A; rw [h])
  have he₁ : e ∈ star g u := by simp [star,u,v,Ne.symm hn,show (g e).2 ≠ (g e).1 from hn.symm]
  have he₂ : e ∈ star g v := by simp [star,u,v,hn,show (g e).1 ≠ (g e).2 from hn]
  have hd : ¬ (u ∈ A ↔ v ∈ A) := mem_border.mp he
  have h₁ : u ∈ A → v ∉ B := fun ha hb => disjoint_left.mp (h u ha v hb) he₁ he₂
  have h₂ : v ∈ A → u ∉ B := fun ha hb => disjoint_left.mp (h v ha u hb) he₂ he₁
  constructor
  · by_cases ha : u ∈ A
    · have hv : v ∉ A := fun hv => hd (iff_of_true ha hv)
      exact mem_biUnion.mpr ⟨v,by simp [hs,hv,h₁ ha],he₂⟩
    have hv : v ∈ A := by by_contra hv; exact hd (iff_of_false ha hv)
    exact mem_biUnion.mpr ⟨u,by simp [hs,ha,h₂ hv],he₁⟩
  · intro hb
    apply (mem_border.mp hb)
    change u ∈ B ↔ v ∈ B
    exact iff_of_false (fun h => (hd (iff_of_false (fun hu => disjoint_left.mp hd' hu h)
      (fun hv => h₂ hv h)))) (fun h => hd (iff_of_false (fun hu => h₁ hu h)
      (fun hv => disjoint_left.mp hd' hv h)))

private theorem many_sites (hg : Quartic g)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    (ha : A.Nonempty) (hab : Disjoint A B)
    (h : ∀ a ∈ A, ∀ b ∈ B, Disjoint (star g a) (star g b))
    (hle : ((A ∪ B)ᶜ).card ≤ 2) : 2 ≤ A.card := by
  by_contra! hh
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show A.card = 1 by have := card_pos.mpr ha; omega)
  let S := (({a} : Finset V) ∪ B)ᶜ
  have hsub : star g a ⊆ S.biUnion (fun u => star g a ∩ star g u) := by
    intro e he
    have he' : e ∈ border g {a} := by simpa [star,border] using he
    obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp (border_site hab h (S := S) rfl he').1
    exact mem_biUnion.mpr ⟨u,hu,mem_inter.mpr ⟨he,hu'⟩⟩
  have ht := (card_le_card hsub).trans card_biUnion_le
  have hu : (∑ u ∈ S, (star g a ∩ star g u).card) ≤ ∑ _u ∈ S, 1 :=
    sum_le_sum fun u hu => hs a u (by rintro rfl; simp [S] at hu)
  rw [hg.degree] at ht
  simp only [sum_const,smul_eq_mul,mul_one] at hu
  change S.card ≤ 2 at hle
  omega

/-- The six-edge condition implies that deletion of two vertices preserves connectivity. -/
theorem SixCuts.three_sites (hc : SixCuts g) (hg : Quartic g)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    (A B : Finset V) (ha : A.Nonempty) (hb : B.Nonempty) (hab : Disjoint A B)
    (h : ∀ a ∈ A, ∀ b ∈ B, Disjoint (star g a) (star g b)) :
    3 ≤ (A ∪ B)ᶜ.card := by
  by_contra! hn
  let S := (A ∪ B)ᶜ
  have hr : ∀ b ∈ B, ∀ a ∈ A, Disjoint (star g b) (star g a) :=
    fun b hb a ha => (h a ha b hb).symm
  have hs' : S = (B ∪ A)ᶜ := by rw [union_comm]
  have h₁ := many_sites hg hs ha hab h (by omega)
  have h₂ := many_sites hg hs hb hab.symm hr (by rw [union_comm]; omega)
  have hu : 6 ≤ (border g A).card := by
    rw [card_border_eq_boundary]
    exact hc A h₁ (h₂.trans (card_le_card (fun b hb => mem_compl.mpr (fun ha =>
      disjoint_left.mp hab ha hb))))
  have hv : 6 ≤ (border g B).card := by
    rw [card_border_eq_boundary]
    exact hc B h₂ (h₁.trans (card_le_card (fun a ha => mem_compl.mpr (fun hb =>
      disjoint_left.mp hab ha hb))))
  have hd : Disjoint (border g A) (border g B) :=
    disjoint_left.mpr (fun ⦃e⦄ he => (border_site hab h (S := S) rfl (e := e) he).2)
  have ht : border g A ∪ border g B ⊆ S.biUnion (star g) :=
    union_subset (fun e h₀ => (border_site hab h rfl h₀).1)
      (fun e h₀ => (border_site hab.symm hr hs' h₀).1)
  have hw := (card_le_card ht).trans card_biUnion_le
  rw [card_union_of_disjoint hd] at hw
  simp only [hg.degree,sum_const,smul_eq_mul] at hw
  change S.card < 3 at hn
  omega

#print axioms SixCuts.three_sites
end

variable {E V : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}

theorem link_width (hg : Quartic g) (hp : Orders g p) (hr : Ports g r) {k : ℕ} (hk : 3 ≤ k)
    (hw : ∀ z, Parity g z → PathSubtour.Nonconstant z →
      k ≤ (univ.filter fun v => ∃ e ∈ star g v, ∃ d ∈ star g v, z e ≠ z d).card) :
    Connected (pairLinks p) univ ∧
    ∀ f : E → E, (∀ e ∈ (univ.image Sum.inl : Finset ((V × Bool) ⊕ V)),
        f (pairLinks p e).1 = f (pairLinks p e).2) →
      k * ((univ.image f).card - 1) ≤
        2 * (univ.filter fun e => f (pairLinks p e).1 ≠ f (pairLinks p e).2).card := by
  let R := (star g none).erase (r 0)
  let W (e : E) : ℕ := if e ∈ R then 1 else 0
  have ht : ∑ e, W e = 3 := by
    have hm : r 0 ∈ star g none := by rw [← hr.2]; exact mem_image_of_mem _ (mem_univ _)
    simp only [W,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,mul_one]
    exact (card_erase_of_mem hm).trans (by rw [hg.degree])
  exact charged_width (by omega) W (ht.le.trans hk) (link_cut_lower (mark_width hp hr hw))

#print axioms link_width

end
end RailBridge.Paired

/-!
# A price bound on every atom

Use a minimum connection between pairs to select the comparisons.
Only the links in the connection can incur a vertex charge.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}
    {A B : V → E} {M : V → ℝ} {w : E → ℝ} {C : Option V → (E → Bool) → ℝ}

theorem free_of_links (hp : Orders g p) (hr : Ports g r) {F : Finset ((V × Bool) ⊕ V)}
    (hF : Connected (pairLinks p) F) (hA : ∀ v, p v 0 = A v) (hB : ∀ v, p v 1 = B v) :
    FreePairs g (univ.filter fun v => Sum.inr v ∉ F) A B := by
  intro v hv
  let L : (V × Bool) ⊕ V := Sum.inr v
  have hL : L ∉ F := (mem_filter.mp hv).2
  obtain ⟨X,hx,hsub,he⟩ := free_correction (g := pairLinks p) {L} F (by simp [hL])
    (odd_connection _ _ fun f h a b _ _ => hF f h a b)
  obtain ⟨q,hq⟩ := even_change hp hr he
  refine ⟨paintBit q,(hq.legal hp hr).paintBit,?_,?_⟩
  · intro e h
    rw [← hr.2] at h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp [paintBit,hq.1]
  intro u hu
  have hs : Sum.inr u ∈ X ↔ v = u := by
    constructor
    · intro hm
      have he : Sum.inr u = L := mem_singleton.mp
        ((mem_union.mp (hsub hm)).resolve_right (mem_filter.mp hu).2)
      exact (Sum.inr.inj he).symm
    rintro rfl
    exact hx (mem_singleton_self _)
  have bit : ∀ a b : ZMod 2, decide (a = 1) ≠ decide (b = 1) ↔ a+b = 1 := by decide
  rw [← hA,← hB,paintBit,paintBit,bit,(hq.2 u).1]
  simp [changeAt,hs]

/-- The maximum price at v is the weight on its link.
The links of minimum total weight can absorb all parity corrections. -/
theorem free_weight (hg : Quartic g) {k : ℕ} (hk : 3 ≤ k)
    (hm : ∀ z, Parity g z → PathSubtour.Nonconstant z →
      k ≤ (univ.filter fun v => ∃ e ∈ star g v, ∃ d ∈ star g v, z e ≠ z d).card)
    (h : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (hM : ∀ v, 0 ≤ M v) :
    ∃ D, FreePairs g D A B ∧ (k : ℝ) * (∑ v ∈ Dᶜ, M v) ≤ 2 * ∑ v, M v := by
  choose p hi he ha hb using fun v =>
    order_marks _ (hg.degree (some v)) (h v).1 (h v).2.1 (h v).2.2
  have hp : Orders g p := fun v => ⟨hi v,he v⟩
  obtain ⟨r,h₁,h₂⟩ := number_star _ (hg.degree none)
  have hr : Ports g r := ⟨h₁,h₂⟩
  letI : Nonempty E := ⟨r 0⟩
  obtain ⟨hc,hd⟩ := link_width hg hp hr hk hm
  obtain ⟨F,hF,hf⟩ := shared_connections hc (by omega : 0 < k) hd
  let W : (V × Bool) ⊕ V → ℝ := Sum.elim (fun _ => 0) M
  have hw : ∀ e, 0 ≤ W e := by rintro (i|v); exact le_rfl; exact hM v
  have hcost := shared_minimum hc hw (F := F)
    (by intro e h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; rfl) hF hf
  obtain ⟨K,hK,heq⟩ := fee_attained (X := ∅) (w := W) hc
  rw [empty_union] at hK
  refine ⟨_,free_of_links hp hr hK ha hb,?_⟩
  rw [heq,← univ_inter K,← sum_ite_mem,Fintype.sum_sum_type,Fintype.sum_sum_type] at hcost
  simp only [W,Sum.elim_inl,Sum.elim_inr,ite_self,sum_const_zero,zero_add,Nat.cast_ofNat] at hcost
  have he' : (univ.filter fun v => Sum.inr v ∉ K)ᶜ =
      univ.filter fun v => Sum.inr v ∈ K := by ext; simp
  rw [he',sum_filter]
  exact hcost

#print axioms free_weight

/-- Every single marked pair can change at a fixed root. -/
theorem FreePairs.single (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hc : SixCuts g) (v : V) (ha : A v ∈ star g (some v))
    (hb : B v ∈ star g (some v)) (hn : A v ≠ B v) : FreePairs g {v} A B := by
  obtain ⟨p,hi,he,h₀,h₁⟩ := order_marks _ (hg.degree _) ha hb hn
  obtain ⟨q,hq,hz,b,h⟩ := star_change hg hc (hc.simple hg h4) hi he 2
  simp only [FreePairs,mem_singleton,forall_eq,true_iff,iff_true]
  refine ⟨q,hq,hz,?_⟩
  rw [← h₀,← h₁,h,h]
  cases b <;> decide

/-- Each atom permits independent changes on at least a third of any prescribed weight. -/
theorem free_third (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hc : SixCuts g)
    (h : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (hM : ∀ v, 0 ≤ M v) :
    ∃ D, FreePairs g D A B ∧ 3 * (∑ v ∈ Dᶜ, M v) ≤ 2 * ∑ v, M v := by
  have hs := hc.simple hg h4
  have ht := free_weight hg (le_refl 3) (fun _ => mixed_count (by decide : 3 ≤ 4) hg hl hs
    (fun h => (lt_irrefl _ h).elim) (hc.three_sites hg hs)) h hM
  norm_num at ht
  exact ht

/-- Three mixed vertices suffice for the coefficient two ninths.
Four mixed vertices reduce it to one sixth. -/
theorem cap_reply {j : ℕ} (hj : 3 ≤ j)
    (hm : ∀ z, Parity g z → PathSubtour.Nonconstant z →
      j ≤ (univ.filter fun v => ∃ e ∈ star g v, ∃ d ∈ star g v, z e ≠ z d).card)
    (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g) (hc : SixCuts g)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ v, StarPrice (star g v) (C v))
    (h0 : C none = fun _ => 0) (o : V)
    (hM : ∀ v, 0 ≤ M v ∧ ∀ x, C (some v) x ≤ M v)
    {S : Finset E} {k b : ℕ} (hk : b < k)
    (hs : ∀ f : V → V, (∀ e ∈ S, f (interior g o e).1 = f (interior g o e).2) →
      k * ((univ.image f).card - 1) ≤
        b * (univ.filter fun e => f (interior g o e).1 ≠ f (interior g o e).2).card)
    (hle : 6 * (∑ d ∈ S, w d) + 6 * (1/9 + 8/9*((b : ℝ)/k)) * fee (interior g o) w S +
      2 * (∑ v, M v) / (3*j) ≤ ∑ d, w d) : PriceReply g none w C := by
  obtain ⟨A,B,hab,hsigned⟩ := signed_reply h4 hg hc hw hC h0 o
  obtain ⟨D,hD,hd⟩ := free_weight hg hj hm hab (fun v => (hM v).1)
  apply hsigned D hD M (fun v _ => hM v) S k b hk hs
  refine le_trans (add_le_add (le_refl _) ?_) hle
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hd]

#print axioms free_third
#print axioms cap_reply

end
end RailBridge.Paired
