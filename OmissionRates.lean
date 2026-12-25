import ManyPairs.LiftEven
import ManyPairs.LocalLaw
import FourComplements

/-!
# An exact cut condition for arbitrary omissions

Split each vertex at the marked pair and add a link between the halves.
Give the omitted edges rate zero. Each other edge and each link has
rate two thirds. A cut with exactly one edge of positive rate is the
only obstruction. The graph of positive edges can be disconnected.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E}

omit [Fintype E] in
private theorem two_thirds_cut (A B : Finset E) (hc : (B \ A).card ≠ 1) :
    LocalParity 3 (fun e => if e ∈ A then 0 else 2) B := by
  intro d h
  let p (e : E) : ℕ := if e ∈ A then 0 else 2
  let c e := if d e then 3 - p e else p e
  have h₁ : (∑ e ∈ B, (d e).toNat) ≤ ∑ e ∈ B, c e := by
    refine sum_le_sum fun e _ => ?_
    cases hd : d e <;> by_cases ha : e ∈ A <;> simp [c,p,ha,hd]
  have h₂ : (∑ e ∈ B, p e) ≤ (∑ e ∈ B, c e) + ∑ e ∈ B, (d e).toNat := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    cases hd : d e <;> by_cases ha : e ∈ A <;> simp [c,p,ha,hd]
  have h₃ : 3 * (∑ e ∈ B, (d e).toNat) ≤ (∑ e ∈ B, c e) + ∑ e ∈ B, p e := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    cases hd : d e <;> by_cases ha : e ∈ A <;> simp [c,p,ha,hd]
  have hs : (∑ e ∈ B, p e) = (B \ A).card * 2 := by
    rw [show B \ A = B.filter (· ∉ A) by ext; simp,← smul_eq_mul,← sum_const,sum_filter]
    simp [p,ite_not]
  change 3 ≤ ∑ e ∈ B, c e
  rw [Nat.odd_iff] at h
  omega

private theorem omission_cut_count
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    {D : Finset E} {q : ℕ} {X : Fin (3*q) → Finset E}
    (hX : ∀ i, EvenState g (X i))
    (hf : ∀ a, (∑ i, if a ∈ X i then 1 else 0 : ℕ) = q * (if a ∈ D then 0 else 2))
    (hM : ∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0 : ℕ) = q * 2) (U : Finset (V ⊕ V)) :
    let B := border (manySplit g id M) U \ D.image Sum.inl
    ∃ Y : Fin (3*q) → Finset (E ⊕ V),
      (∀ i e, Sum.inl e ∈ Y i ↔ e ∈ X i) ∧
      (∀ i, Even (B ∩ Y i).card) ∧ (∑ i, (B ∩ Y i).card) = B.card * (q * 2) := by
  intro B
  let A : Finset (E ⊕ V) := D.image Sum.inl
  choose Y hY ha hb using fun i => manySplit_lift (v := id) hl hm Function.injective_id (hX i)
  have hn (i) : Y i ⊆ Aᶜ := by
    intro a h
    apply mem_compl.mpr
    intro he
    obtain ⟨e,hd,rfl⟩ := mem_image.mp he
    have hle := single_le_sum (s := univ) (f := fun j => if e ∈ X j then 1 else (0:ℕ))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp [hf,hd,(ha i e).mp h] at hle
  refine ⟨Y,ha,fun i => ?_,?_⟩
  · have he : B ∩ Y i = Y i ∩ border (manySplit g id M) U := by
      ext a
      simp only [B,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,mem_compl.mp (hn i h.1)⟩,h.1⟩⟩
    rw [he]
    exact even_inter_border (hY i) U
  simp only [← filter_mem_eq_inter,card_filter]
  rw [sum_comm,show B.card * (q * 2) = ∑ _x ∈ B, q * 2 by rw [sum_const,smul_eq_mul]]
  refine sum_congr rfl fun z hz => ?_
  cases z with
  | inl e =>
    have he : e ∉ D := fun h => (mem_sdiff.mp hz).2 (mem_image_of_mem Sum.inl h)
    simp only [ha,hf,if_neg he]
  | inr v => simp only [hb,hM]

/-- Each cut with three remaining edges has two selected edges in each
row. In particular two of its physical edges cannot both have color zero. -/
theorem omission_three_cut
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    {D : Finset E} {q : ℕ} {X : Fin (3*q) → Finset E}
    (hX : ∀ i, EvenState g (X i))
    (hf : ∀ a, (∑ i, if a ∈ X i then 1 else 0 : ℕ) = q * (if a ∈ D then 0 else 2))
    (hM : ∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0 : ℕ) = q * 2) (U : Finset (V ⊕ V))
    (hc : (border (manySplit g id M) U \ D.image Sum.inl).card = 3)
    {e f : E} (hne : e ≠ f)
    (he : Sum.inl e ∈ border (manySplit g id M) U \ D.image Sum.inl)
    (hf' : Sum.inl f ∈ border (manySplit g id M) U \ D.image Sum.inl) (i) (hi : e ∉ X i) : f ∈ X i := by
  let B := border (manySplit g id M) U \ D.image Sum.inl
  obtain ⟨Y,ha,heven,hs⟩ := omission_cut_count hl hm hX hf hM U
  have hb (j) (_ : j ∈ univ) : (B ∩ Y j).card ≤ 2 := by
    have h := card_le_card (show B ∩ Y j ⊆ B from inter_subset_left)
    have ht := heven j
    change Even (B ∩ Y j).card at ht
    rw [Nat.even_iff] at ht
    change B.card = 3 at hc
    omega
  have heq : (B ∩ Y i).card = 2 := by
    refine (sum_eq_sum_iff_of_le hb).mp ?_ i (mem_univ _)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hs,hc]
    ring
  have hcard : (B \ (B ∩ Y i)).card = 1 := by
    rw [card_sdiff inter_subset_left,heq,hc]
  by_contra h
  have hmem (d : E) (hd : Sum.inl d ∈ B) (h' : d ∉ X i) : Sum.inl d ∈ B \ (B ∩ Y i) :=
    mem_sdiff.mpr ⟨hd,fun ht => h' ((ha i d).mp (mem_inter.mp ht).2)⟩
  exact hne (Sum.inl.inj (card_le_one.mp hcard.le _ (hmem e he hi) _ (hmem f hf' h)))

/-- A set of omissions of any size is possible exactly when the remaining
graph with the links has no bridge. -/
theorem omission_rates_iff (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2) (D : Finset E) :
    (∀ U, (border (manySplit g id M) U \ D.image Sum.inl).card ≠ 1) ↔
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ a, (∑ i, if a ∈ X i then 1 else 0 : ℕ) = q * (if a ∈ D then 0 else 2)) ∧
      ∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0 : ℕ) = q * 2 := by
  let A : Finset (E ⊕ V) := D.image Sum.inl
  let p (e : E) : ℕ := if e ∈ D then 0 else 2
  let L := manySplit g id M
  constructor
  · intro hc
    refine split_cut_rates (p := p) (z := fun _ => 2) (v := id) hl (by decide : 0 < 3)
      (fun _ => by unfold p; split <;> decide) (fun _ => by norm_num) hm Function.injective_id ?_
    intro f _
    let U := univ.filter fun u => f u
    have hb : (univ.filter fun a => f (L a).1 ≠ f (L a).2) = border L U := by
      ext a
      cases h : f (L a).1 <;> cases k : f (L a).2 <;> simp [U,border,h,k]
    have hp : Sum.elim p (fun _ : V => (2:ℕ)) = fun e => if e ∈ A then 0 else 2 := by
      funext a
      cases a <;> simp [p,A]
    rw [hp,hb]
    exact two_thirds_cut A _ (hc U)
  rintro ⟨q,hq,X,hX,hf,hM⟩ U hU
  obtain ⟨Y,_,heven,hs⟩ := omission_cut_count hl hm hX hf hM U
  rw [hU,one_mul] at hs
  have hz : (∑ i, ((border (manySplit g id M) U \ D.image Sum.inl) ∩ Y i).card) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have hh := (card_le_card (inter_subset_left (s₁ := border (manySplit g id M) U \ D.image Sum.inl)
      (s₂ := Y i))).trans hU.le
    have he := heven i
    rw [Nat.even_iff] at he
    omega
  omega

#print axioms omission_rates_iff

end
end RailBridge.Paired
