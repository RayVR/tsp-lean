import SixPorts.Law

/-!
# The two triples and the local comparisons

Choose a triple and a pair in it. The vertex comparisons have the required probabilities.
-/

namespace RailBridge.Trail.Ports
open Finset
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G : Ports V} {T : Finset (Fin 6)} {μ : I → ℝ} {R : I → G.rows}

omit [Fintype V] [DecidableEq V] in
private theorem two_pins (hμ : ∀ i, 0 ≤ μ i) (htot : ∑ i, μ i = 1)
    (a b : I → ZMod 2)
    (ha : (∀ i, a i = 0) ∨ (∑ i, μ i * zeroPay (a i)) = 0)
    (hb : (∀ i, b i = 0) ∨ (∑ i, μ i * zeroPay (b i)) = 0) :
    (∑ i, if a i + b i = 1 then μ i else 0) ≤ 2/3 := by
  have hz : 0 ≤ ∑ i, μ i * zeroPay (a i + b i) := by
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · simp only [ha,hb,add_zero,zeroPay_zero,← sum_mul,htot]
      norm_num
    · simp only [ha,zero_add,hb,le_refl]
    · simp only [hb,add_zero,ha,le_refl]
    have h : ∀ x y, 0 ≤ zeroPay (x + y) + zeroPay x + zeroPay y := by
      have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have he : (1 : ZMod 2) + 1 = 0 := by decide
      intro x y
      rcases hc x with rfl|rfl <;> rcases hc y with rfl|rfl <;>
        simp only [zero_add,add_zero,he,zeroPay_zero,zeroPay_one] <;> norm_num
    have hall : 0 ≤ ∑ i, μ i * (zeroPay (a i + b i) + zeroPay (a i) + zeroPay (b i)) :=
      sum_nonneg fun i _ => mul_nonneg (hμ i) (h _ _)
    simpa only [mul_add,sum_add_distrib,ha,hb,add_zero] using hall
  rw [pay_sum μ htot] at hz
  linarith

/-- The two selected bits are the minority pair in the indicated triple. -/
def pairWord (T : Finset (Fin 6)) (k : Fin 6) : Word 6 :=
  fun j => if j ∈ T ∧ j ≠ k then 1 else 0

omit [DecidableEq V] in
private theorem three_words (ht : T.card = 3) (htot : ∑ i, μ i = 1)
    (hp : ∀ j ∈ T, ∑ i, μ i * zeroPay (G.x (R i) j) = 0)
    (hz : ∀ i j, j ∉ T → G.x (R i) j = 0) (f : Word 6 → ℝ) :
    ∑ i, μ i * f (G.x (R i)) = (∑ k ∈ T, f (pairWord T k)) / 3 := by
  let e : Fin 3 ≃ ↥T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans ht)).symm
  let t : Fin 3 ↪ Fin 6 := e.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i) : t i ∈ T := (e i).property
  have hT : univ.map t = T := by
    ext k
    rw [mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact he _
    intro hk
    obtain ⟨i,hi⟩ := e.surjective ⟨k,hk⟩
    exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  let s (i : I) (k : Fin 3) := G.x (R i) (t k)
  have hs (i) : ∑ k, s i k = 0 :=
    even_restrict t _ (by rw [hT]; exact hz i) (G.x_even _)
  have hsp (k : Fin 3) : place t (fun j => if j = k then 0 else 1) = pairWord T (t k) := by
    have haux : ∀ j, j ∉ univ.map t → pairWord T (t k) j = 0 := by
      rw [hT]
      intro j hj
      simp [pairWord,hj]
    apply Eq.trans _ (place_restrict t _ haux).symm
    apply congrArg (place t)
    funext j
    simp [pairWord,he,t.injective.eq_iff]
  have hpt (i : I) : place t (s i) = G.x (R i) :=
    (place_restrict t _ (by rw [hT]; exact hz i)).symm
  have F := three_spoke_average μ s htot hs (fun k => hp _ (he k)) (fun w => f (place t w))
  simp only [hpt] at F
  have hsum : (∑ k ∈ T, f (pairWord T k)) = ∑ j, f (pairWord T (t j)) := by
    exact (sum_congr hT.symm fun _ _ => rfl).trans (sum_map _ _ _)
  rw [F,hsum,Fin.sum_univ_three,← hsp,← hsp,← hsp]
  congr 5


private theorem local_law (G : Ports V) (hg : G.Regular) (ht : T.card = 3) :
    ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (R : I → G.rows),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧
      (∀ f : Word 6 → ℝ, ∑ i, μ i * f (G.x (R i)) = (∑ k ∈ T, f (pairWord T k)) / 3) ∧
      (∀ v, (∑ i, if G.d v (R i) = 1 then μ i else 0) = 2/3) ∧
      (∀ p, G.rev p ≠ p → (∑ i, if (R i).val p = 1 then μ i else 0) = 2/3) ∧
      ∀ p q, (∑ i, if (R i).val p + (R i).val q = 1 then μ i else 0) ≤ 2/3 := by
  obtain ⟨I,hI,μ,R,hμ,htot,hd,hp,he,hz⟩ := G.select_stubs hg T (Or.inr ht)
  refine ⟨I,hI,μ,R,hμ,htot,three_words ht htot hp hz,?_,?_,?_⟩
  · intro v
    linarith [hd v,pay_sum μ htot fun i => G.d v (R i)]
  · intro p h
    linarith [he p h,pay_sum μ htot fun i => (R i).val p]
  have hpin (p : Pin V) : (∀ i, (R i).val p = 0) ∨ ∑ i, μ i * zeroPay ((R i).val p) = 0 := by
    by_cases hne : G.rev p = p
    · obtain ⟨j,rfl⟩ := (G.fixed p).mp hne
      by_cases hj : j ∈ T
      · exact Or.inr (hp j hj)
      exact Or.inl (fun i => hz i j hj)
    exact Or.inr (he _ hne)
  exact fun p q => two_pins hμ htot _ _ (hpin p) (hpin q)

/-- The pair is in the same triple as k. The third index in that triple is k. -/
def minority (T : Finset (Fin 6)) (k : Fin 6) : Word 6 :=
  if k ∈ T then pairWord T k else pairWord Tᶜ k

/-- For any partition of the six ports into two triples, a law with the six
minority pairs meets the marked equality and all comparison upper bounds.
The law also specifies the exact frequency of each internal edge. -/
theorem pair_law (G : Ports V) (hg : G.Regular) (ht : T.card = 3) :
    ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (R : I → G.rows),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧
      (∀ f : Word 6 → ℝ, ∑ i, μ i * f (G.x (R i)) = (∑ k, f (minority T k)) / 6) ∧
      (∀ v, (∑ i, if G.d v (R i) = 1 then μ i else 0) = 2/3) ∧
      (∀ p, G.rev p ≠ p → (∑ i, if (R i).val p = 1 then μ i else 0) = 2/3) ∧
      ∀ p q, (∑ i, if (R i).val p + (R i).val q = 1 then μ i else 0) ≤ 2/3 := by
  have ht' : Tᶜ.card = 3 := by simp [card_compl,ht]
  obtain ⟨I,hI,μ,R,hμ,htot,hw,hd,he,hp⟩ := local_law G hg ht
  obtain ⟨J,hJ,ν,Q,hν,htot',hw',hd',he',hp'⟩ := local_law G hg ht'
  have half (b : Prop) [Decidable b] (t : ℝ) :
      (if b then t / 2 else 0) = (if b then t else 0) / 2 := by split <;> simp
  refine ⟨I ⊕ J,inferInstance,Sum.elim (fun i => μ i / 2) (fun j => ν j / 2),
    Sum.elim R Q,?_,?_,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact div_nonneg (hμ i) (by norm_num)
    exact div_nonneg (hν j) (by norm_num)
  · simp [Fintype.sum_sum_type,← sum_div,htot,htot']
    norm_num
  · intro f
    have hsum : (∑ k, f (minority T k)) =
        (∑ k ∈ T, f (pairWord T k)) + ∑ k ∈ Tᶜ, f (pairWord Tᶜ k) := by
      rw [← sum_add_sum_compl T]
      congr 1
      · exact sum_congr rfl fun k hk => by simp [minority,hk]
      exact sum_congr rfl fun k hk => by simp [minority,mem_compl.mp hk]
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,div_mul_eq_mul_div,
      ← sum_div,hw,hw',hsum]
    ring
  · intro v
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,half,← sum_div,
      hd,hd']
    norm_num
  · intro p h
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,half,← sum_div,
      he _ h,he' _ h]
    norm_num
  intro p q
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,half,← sum_div]
  linarith [hp p q,hp' p q]

#print axioms pair_law

end
end RailBridge.Trail.Ports
