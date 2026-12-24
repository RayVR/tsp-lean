import ForkTests
import ManyPairs.SixRates

/-!
# A color distribution for one prescribed removal

Omit at most three edges. Give each other edge and each marked comparison
frequency two thirds. Each half of a marked star must keep an edge.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem cut_rates_of_four {p : E → ℕ} (hp : ∀ e, p e ≤ 2) {B : Finset E}
    (h : 4 ≤ ∑ e ∈ B, p e) : LocalParity 3 p B := by
  intro d hd
  let cost e := if d e then 3 - p e else p e
  have h₁ : (∑ e ∈ B, (d e).toNat) ≤ ∑ e ∈ B, cost e := by
    apply sum_le_sum
    intro e _
    have := hp e
    cases he : d e <;> simp [cost, he]
    omega
  have h₂ : (∑ e ∈ B, p e) ≤ (∑ e ∈ B, cost e) + ∑ e ∈ B, (d e).toNat := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro e _
    have := hp e
    cases he : d e <;> simp [cost, he]
    omega
  change 3 ≤ ∑ e ∈ B, cost e
  rw [Nat.odd_iff] at hd
  omega

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem active_triangle (D B : Finset E) (hc : B.card = 2)
    (ha : ¬ B ⊆ D) :
    PairTriangle 3 (fun e => if e ∈ D then 0 else 2) B 2 := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  simp only [PairTriangle,sum_pair hab,insert_subset_iff,singleton_subset_iff] at ha ⊢
  by_cases h : a ∈ D <;> by_cases k : b ∈ D <;> simp [h,k] at ha ⊢

/-- Three omissions leave enough total frequency on every cut outside the stars. -/
theorem three_omissions (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (D : Finset E) (hd : D.card ≤ 3) (M : V → Finset E)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (ha : ∀ v, ¬ M v ⊆ D) (hb : ∀ v, ¬ star g v \ M v ⊆ D) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 0 else 2)) ∧
      ∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0) = q * 2 := by
  let p : E → ℕ := fun e => if e ∈ D then 0 else 2
  let z : V → ℕ := fun _ => 2
  have ht (v) : PairTriangle 3 p (M v) (z v) ∧ PairTriangle 3 p (star g v \ M v) (z v) :=
    ⟨active_triangle D _ (hm v).2 (ha v),
      active_triangle D _ (by rw [card_sdiff (hm v).1,hg.degree,(hm v).2]) (hb v)⟩
  have hr (x : V) (h : ∀ i, id i ≠ x) : LocalParity 3 p (star g x) := (h x rfl).elim
  refine split_cut_rates (v := id) (p := p) (z := z) hl (by decide : 0 < 3)
    (fun e => by simp [p]; split <;> decide) (fun _ => by norm_num [z]) hm Function.injective_id ?_
  intro f hf
  rcases split_cut_or_star hg hl h6 hn id M hm Function.injective_id f hf with
    hbig | ⟨x,hx⟩ | ⟨x,hx⟩
  · let B := univ.filter fun a => f (manySplit g id M a).1 ≠ f (manySplit g id M a).2
    let c := Sum.elim (fun _ : E => (1 : ℕ)) (fun _ : V => 2)
    let O : Finset (E ⊕ V) := D.image Sum.inl
    have ho : (∑ a ∈ B, if a ∈ O then 1 else 0 : ℕ) ≤ 3 := by
      rw [← card_filter]
      exact (card_le_card (show B.filter (· ∈ O) ⊆ O from fun _ h => (mem_filter.mp h).2)).trans
        (card_image_le.trans hd)
    have hw : (∑ a ∈ B, c a) ≤ (∑ a ∈ B, Sum.elim p z a) +
        ∑ a ∈ B, if a ∈ O then 1 else 0 := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      rintro (e|v) _
      · by_cases he : e ∈ D <;> simp [c,O,p,he]
      · simp [c,z,O]
    have he : Even (∑ a ∈ B, Sum.elim p z a) := by
      apply Finset.even_sum
      rintro (e|v) _
      · by_cases he : e ∈ D <;> simp [p,he]
      · exact ⟨1,rfl⟩
    apply cut_rates_of_four
    · rintro (e|v)
      · unfold p
        simp only [Sum.elim_inl]
        split <;> decide
      · exact le_rfl
    change 6 ≤ ∑ a ∈ B, c a at hbig
    change 4 ≤ ∑ a ∈ B, Sum.elim p z a
    rw [Nat.even_iff] at he
    omega
  · rw [hx]
    exact split_local hl hg hm Function.injective_id hr ht x
  · rw [hx]
    exact (all_local hg hm (fun _ => by norm_num [z]) hr ht x).left z

#print axioms three_omissions
end
end RailBridge.Paired

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- Fix arms two and three at zero. Only the test with three root splits needs
a third omission. The extra edge avoids the ends of both omitted arms. -/
theorem Arms.omissions (h : Arms g v p a) (hg : Quartic g)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0) (s : Fin 4) :
    ∃ D : Finset E, D.card ≤ 3 ∧
      (∀ i, p i ∈ D ↔ i = 2 ∨ i = 3) ∧
      (star g u.val ∩ D).card = (if s = 0 then 1 else 0) ∧
      (∀ t : Rest v, (star g t.val ∩ D).card ≤ 1) ∧
      ∀ e ∈ D, e ∉ star g v → e ∈ star g u.val := by
  have hn2 : a 2 ≠ u := fun he => absurd (hu 2 he) (by decide)
  have hn3 : a 3 ≠ u := fun he => absurd (hu 3 he) (by decide)
  have hs := h6.simple hg hn
  let U := star g u.val
  let A := U ∩ star g v
  let B := U ∩ star g (a 2).val
  let F := U ∩ star g (a 3).val
  have ha : A.card ≤ 1 := hs _ _ u.property
  have hb : B.card ≤ 1 := hs _ _ (fun he => hn2 (Subtype.ext he.symm))
  have hf : F.card ≤ 1 := hs _ _ (fun he => hn3 (Subtype.ext he.symm))
  have hlt : (A ∪ B ∪ F).card < U.card := by
    have : U.card = 4 := hg.degree _
    have := card_union_le (A ∪ B) F
    have := card_union_le A B
    omega
  obtain ⟨e,he,he'⟩ := exists_mem_not_mem_of_card_lt_card hlt
  have hev : e ∉ star g v := fun hd =>
    he' (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨he,hd⟩)))
  have he2 : e ∉ star g (a 2).val := fun hd =>
    he' (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨he,hd⟩)))
  have he3 : e ∉ star g (a 3).val := fun hd =>
    he' (mem_union_right _ (mem_inter.mpr ⟨he,hd⟩))
  have hp (i) : p i ∈ star g v := h.image ▸ mem_image_of_mem p (mem_univ i)
  have hne (i) : p i ≠ e := fun hi => hev (hi ▸ hp i)
  let D := if s = 0 then insert e {p 2,p 3} else ({p 2,p 3} : Finset E)
  have hd (d : E) : d ∈ D ↔ (s = 0 ∧ d = e) ∨ d = p 2 ∨ d = p 3 := by
    by_cases hz : s = 0 <;> simp [D,hz]

  refine ⟨D,?_,fun i => by simp [hd,hne,h.distinct.eq_iff],?_,?_,?_⟩
  · have hcard := card_insert_le e ({p 2,p 3} : Finset E)
    rw [card_pair (h.distinct.ne (by decide : (2 : Fin 4) ≠ 3))] at hcard
    unfold D
    split
    · exact hcard
    · rw [card_pair (h.distinct.ne (by decide))]
      decide
  · have h2 := mt (h.incident 2 u).mp hn2
    have h3 := mt (h.incident 3 u).mp hn3
    have heU : e ∈ star g u.val := he
    by_cases hz : s = 0 <;> simp [D,hz,inter_insert_of_mem,heU,h2,h3]
  · intro t
    by_cases ht : e ∈ star g t.val
    · have h2 : p 2 ∉ star g t.val := fun h' => he2 ((h.incident _ _ |>.mp h').symm ▸ ht)
      have h3 : p 3 ∉ star g t.val := fun h' => he3 ((h.incident _ _ |>.mp h').symm ▸ ht)
      by_cases hz : s = 0 <;> simp [D,hz,inter_insert_of_mem,ht,h2,h3]
    apply le_trans _ (hs _ _ t.property)
    apply card_le_card
    intro d hm
    obtain ⟨hk,hmem⟩ := mem_inter.mp hm
    refine mem_inter.mpr ⟨hk,?_⟩
    rcases (hd _).mp hmem with ⟨_,rfl⟩|rfl|rfl
    · exact (ht hk).elim
    · exact hp 2
    · exact hp 3
  · intro d hmem hn
    rcases (hd _).mp hmem with ⟨_,rfl⟩|rfl|rfl
    · exact he
    · exact (hn (hp 2)).elim
    · exact (hn (hp 3)).elim

end
end RailBridge.Paired

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem mark_count (X : Finset E) (d e : E) (hne : d ≠ e) :
    (if Odd (X ∩ {d,e}).card then 1 else 0 : ℕ) =
      (if decide (d ∈ X) = decide (e ∈ X) then 0 else 1) := by
  by_cases hd : d ∈ X <;> by_cases he : e ∈ X <;>
    simp [hd,he,inter_insert_of_mem,hne,Odd]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem pair_count_le {q : ℕ} (x : Fin (3*q) → E → Bool)
    (h : ∀ d, (∑ i, (x i d).toNat) = 0 ∨ (∑ i, (x i d).toNat) = 2*q)
    (d e : E) : (∑ i, if x i d = x i e then 0 else 1 : ℕ) ≤ 2*q := by
  let k (i : Fin (3*q)) : ℕ := if x i d = x i e then 0 else 1
  have h₁ : (∑ i, k i) ≤ (∑ i, (x i d).toNat) + ∑ i, (x i e).toNat := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold k; cases x i d <;> cases x i e <;> decide
  have h₂ : (∑ i, k i) + (∑ i, (x i d).toNat) + (∑ i, (x i e).toNat) ≤ 3*q*2 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    simpa using (sum_le_card_nsmul univ (fun i => k i + (x i d).toNat + (x i e).toNat) 2
      (by intro i _; dsimp only [k]; cases x i d <;> cases x i e <;> decide))
  change (∑ i, k i) ≤ 2*q
  have := h d
  have := h e
  omega

/-- Give one pair at each other vertex. No pair may have two omitted edges.
Parity forces a common color on arms zero and one. -/
theorem Arms.marked_rows (h : Arms g v p a) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (D : Finset E) (hd : D.card ≤ 3) (hv : ∀ i, p i ∈ D ↔ i = 2 ∨ i = 3)
    (ht : ∀ t : Rest v, (star g t.val ∩ D).card ≤ 1)
    (A B : Rest v → E) (hm : ∀ t, A t ∈ star g t.val ∧ B t ∈ star g t.val ∧ A t ≠ B t) :
    ∃ q : ℕ, 0 < q ∧ ∃ x : Fin (3*q) → Smaller g v → Bool,
      (∀ i, Parity (smooth g a) (x i)) ∧
      (∀ e, (∑ i, (x i (collapse g v p e)).toNat) = if e ∈ D then 0 else 2*q) ∧
      (∀ t, (∑ i, if x i (collapse g v p (A t)) = x i (collapse g v p (B t))
        then 0 else 1 : ℕ) = 2*q) := by
  let M (t : V) := if ht : t = v then ({p 0,p 2} : Finset E) else {A ⟨t,ht⟩, B ⟨t,ht⟩}
  have hp (i) : p i ∈ star g v := h.image ▸ mem_image_of_mem p (mem_univ i)
  have hM (t) : M t ⊆ star g t ∧ (M t).card = 2 := by
    by_cases he : t = v
    · subst t
      simp [M,insert_subset_iff,singleton_subset_iff,hp,h.distinct.eq_iff]
    let j : Rest v := ⟨t,he⟩
    have hj := hm j
    simp only [M,dif_neg he,insert_subset_iff,singleton_subset_iff]
    exact ⟨⟨hj.1,hj.2.1⟩,card_pair hj.2.2⟩
  have hnot (t : Rest v) (S : Finset E) (hs : S ⊆ star g t.val) (hc : S.card = 2) :
      ¬ S ⊆ D := by
    intro hf
    have := (card_le_card (subset_inter hs hf)).trans (ht t)
    omega
  have h₁ (t) : ¬ M t ⊆ D := by
    by_cases he : t = v
    · subst t
      simp [M,insert_subset_iff,hv]
    exact hnot ⟨t,he⟩ _ (hM t).1 (hM t).2
  have h₂ (t) : ¬ star g t \ M t ⊆ D := by
    by_cases he : t = v
    · subst t
      intro hsub
      have hh := (hv 1).mp (hsub (mem_sdiff.mpr ⟨hp 1,by simp [M,h.distinct.eq_iff]⟩))
      revert hh
      decide
    exact hnot ⟨t,he⟩ _ sdiff_subset (by rw [card_sdiff (hM t).1,hg.degree,(hM t).2])
  obtain ⟨q,hq,X,hX,hf,hodd⟩ := three_omissions hg hl h6 hn D hd M hM h₁ h₂
  let y (i : Fin (3*q)) (e : E) := decide (e ∈ X i)
  have ybit (i e) : (y i e).toNat = if e ∈ X i then 1 else 0 := by
    by_cases he : e ∈ X i <;> simp [y,he]
  have hy (i) : Parity g (y i) := by
    intro t
    have hh := CycleMidpoint.degree_even (hX i) t
    rw [inter_comm,← filter_mem_eq_inter,card_filter] at hh
    simpa only [ybit] using hh
  have hy0 (j) (hj : j = 2 ∨ j = 3) (i) : y i (p j) = false := by
    have ht' := hf (p j)
    rw [if_pos ((hv j).mpr hj),mul_zero,sum_eq_zero_iff] at ht'
    simpa [y] using ht' i (mem_univ _)
  have hy1 (i) : y i (p 0) = y i (p 1) := by
    have hh := hy i v
    rw [← h.image,sum_image h.distinct.injOn,Fin.sum_univ_four,
      hy0 2 (Or.inl rfl),hy0 3 (Or.inr rfl)] at hh
    revert hh
    generalize y i (p 0) = l
    generalize y i (p 1) = r
    cases l <;> cases r <;> decide
  let x (i : Fin (3*q)) := y i ∘ repArm (g := g) (v := v) p
  have heq (i) (e) : x i (collapse g v p e) = y i e := by
    rcases h.cases hl e with ⟨d,rfl⟩|⟨j,rfl⟩
    · simp [x,collapse_keep,repArm]
    rw [h.at_arm]
    fin_cases j <;> simp [x,repArm,hy1,hy0]
  refine ⟨q,hq,x,?_,?_,?_⟩
  · intro i t
    rw [h.local_count hl]
    simp_rw [heq]
    exact hy _ _
  · intro e
    simp_rw [heq]
    simpa [ybit,mul_ite,mul_comm] using hf e
  · intro t
    have hodd' := hodd t.val
    rw [show M t.val = {A t,B t} from dif_neg t.property] at hodd'
    simp_rw [mark_count _ _ _ (hm t).2.2] at hodd'
    simp_rw [heq]
    exact hodd'.trans (mul_comm _ _)

#print axioms Arms.marked_rows
end
end RailBridge.Paired

namespace RailBridge.Paired
open Finset

private theorem degree_bounds (b : Fin 4 → Bool) (h : Even (∑ j, (b j).toNat)) :
    (∑ j, (b j).toNat) ≤ 2 + 2 * (if cutState b = 0 then 1 else 0) ∧
    ∀ j, b j = false → (∑ j, (b j).toNat) + 2 * (if cutState b = 0 then 1 else 0) ≤ 2 := by
  have key : ∀ a b c d : Bool, Even (∑ j, (![a,b,c,d] j).toNat) →
      (∑ j, (![a,b,c,d] j).toNat) ≤ 2 + 2 * (if cutState ![a,b,c,d] = 0 then 1 else 0) ∧
      ∀ j, ![a,b,c,d] j = false →
      (∑ j, (![a,b,c,d] j).toNat) + 2 * (if cutState ![a,b,c,d] = 0 then 1 else 0) ≤ 2 := by
    decide
  have he : ![b 0,b 1,b 2,b 3] = b := by funext i; fin_cases i <;> rfl
  have hh := key (b 0) (b 1) (b 2) (b 3)
  rw [he] at hh
  exact hh h

private theorem state_degree (b : Fin 4 → Bool) (h : Even (∑ j, (b j).toNat)) :
    2 ≤ (∑ j, (b j).toNat) + 2 * (if cutState b = 0 then 1 else 0) ∧
    2 * (b 0).toNat + (if cutState b ≠ 0 ∧ b 0 = false then 1 else 0) ≤ ∑ j, (b j).toNat := by
  have key : ∀ a b c d : Bool, Even (∑ j, (![a,b,c,d] j).toNat) →
      2 ≤ (∑ j, (![a,b,c,d] j).toNat) + 2 * (if cutState ![a,b,c,d] = 0 then 1 else 0) ∧
      2 * a.toNat + (if cutState ![a,b,c,d] ≠ 0 ∧ a = false then 1 else 0) ≤
        ∑ j, (![a,b,c,d] j).toNat := by decide
  have he : ![b 0,b 1,b 2,b 3] = b := by funext i; fin_cases i <;> rfl
  have hh := key (b 0) (b 1) (b 2) (b 3)
  rw [he] at hh
  exact hh h

/-- With one omission the root has three equally frequent splits. With zero or
two omissions the mark excludes its split. The monochrome state then has
frequency one third. -/
theorem root_counts {E : Type} [DecidableEq E] {q : ℕ} (x : Fin (3*q) → E → Bool)
    (r : Fin 4 → E) (hr : Function.Injective r) (D : Finset E) (s : Fin 4)
    (he : ∀ i, Even (∑ j, (x i (r j)).toNat))
    (hd : (univ.image r ∩ D).card = (if s = 0 then 1 else 0) ∨
      (s ≠ 0 ∧ (univ.image r ∩ D).card = 2 ∧ r 0 ∉ D))
    (hf : ∀ j, (∑ i, (x i (r j)).toNat) = if r j ∈ D then 0 else 2*q)
    (hm : s ≠ 0 → (∑ i, if x i (r 0) = x i (r s) then 0 else 1 : ℕ) = 2*q) :
    let n : Fin 4 → ℕ := fun k => ∑ i, if cutState (x i ∘ r) = k then 1 else 0
    (s = 0 → n 1 = q ∧ n 2 = q ∧ n 3 = q) ∧
    (s ≠ 0 → n 0 = q ∧ n s = 0 ∧ ∀ a, a ≠ 0 →
      (∑ i, if cutState (x i ∘ r) = a ∧ x i (r 0) = false then 1 else 0 : ℕ) ≤
       ∑ i, if cutState (x i ∘ r) = a ∧ x i (r 0) = true then 1 else 0) := by
  intro n
  let m i := ∑ j, (x i (r j)).toNat
  have total : ∑ i, m i = (4 - (univ.image r ∩ D).card) * (2*q) := by
    unfold m
    rw [sum_comm]
    simp_rw [hf]
    rw [← sum_image hr.injOn (f := fun e => if e ∈ D then 0 else 2*q)]
    rw [show (∑ e ∈ univ.image r, if e ∈ D then 0 else 2*q) =
      ∑ _ ∈ univ.image r \ D, 2*q by rw [sdiff_eq_filter,sum_filter]; simp]
    have hc := card_sdiff_add_card_inter (univ.image r) D
    rw [card_image_of_injective _ hr,card_univ,Fintype.card_fin] at hc
    rw [sum_const,smul_eq_mul,show (univ.image r \ D).card = 4 -
      (univ.image r ∩ D).card by omega]
  have counts (k : Fin 4) (hk : k ≠ 0) : n 0 + n k +
      (∑ i, if x i (r 0) = x i (r k) then 0 else 1 : ℕ) = 3*q := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    change (∑ i, if cutState (x i ∘ r) = 0 then 1 else 0) +
      (∑ i, if cutState (x i ∘ r) = j.succ then 1 else 0) + _ = _
    rw [← sum_add_distrib, ← sum_add_distrib]
    conv => rhs; rw [show 3*q = ∑ _ : Fin (3*q), 1 by simp]
    apply sum_congr rfl
    intro i _
    have hh : x i (r 0) = x i (r j.succ) ↔
        cutState (x i ∘ r) = 0 ∨ cutState (x i ∘ r) = j.succ :=
      state_same _ (he i) j
    by_cases hz : cutState (x i ∘ r) = 0
    · simp [hh,hz,Ne.symm (Fin.succ_ne_zero j)]
    by_cases hj : cutState (x i ∘ r) = j.succ <;> simp [hh,hz,hj]
  constructor
  · intro hs
    have hd := hd.resolve_right (fun h => h.1 hs)
    rw [if_pos hs] at hd
    rw [hd] at total
    obtain ⟨e,he'⟩ := card_pos.mp (show 0 < (univ.image r ∩ D).card by omega)
    obtain ⟨her,hed⟩ := mem_inter.mp he'
    obtain ⟨j,_,rfl⟩ := mem_image.mp her
    have hj := hf j
    rw [if_pos hed,sum_eq_zero_iff] at hj
    have low : (∑ i, m i) + 2 * n 0 ≤ 3*q*2 := by
      unfold n
      rw [mul_sum,← sum_add_distrib]
      simpa using sum_le_card_nsmul univ (fun i => m i +
        2 * (if cutState (x i ∘ r) = 0 then 1 else 0)) 2
        (fun i _ => (degree_bounds (x i ∘ r) (he i)).2 j (by simpa using hj i (mem_univ _)))
    have lower (k) (hk : k ≠ 0) : q ≤ n k := by
      have := counts k hk
      have := pair_count_le (fun i => x i ∘ r) (fun d => by
        simp only [Function.comp_apply,hf]; split <;> simp) 0 k
      simp only [Function.comp_apply] at this
      omega
    have ht : n 0 + n 1 + n 2 + n 3 = 3*q := by
      rw [← Fin.sum_univ_four n]
      unfold n
      rw [sum_comm]
      simp
    have := lower 1 (by decide)
    have := lower 2 (by decide)
    have := lower 3 (by decide)
    omega
  · intro hs
    rcases hd with hd|⟨_,hd,hr₀⟩
    case inr.intro.intro =>
      rw [hd] at total
      have lo : 3*q*2 ≤ (∑ i, m i) + 2 * n 0 := by
        unfold n
        rw [mul_sum,show 3*q*2 = ∑ _ : Fin (3*q), 2 by simp,← sum_add_distrib]
        exact sum_le_sum fun i _ => (state_degree (x i ∘ r) (he i)).1
      have := counts s hs
      have := hm hs
      refine ⟨by omega,by omega,fun k hk => ?_⟩
      have hi : 2 * (∑ i, (x i (r 0)).toNat) +
          (∑ i, if cutState (x i ∘ r) = k ∧ x i (r 0) = false then 1 else 0 : ℕ) ≤
          ∑ i, m i := by
        rw [mul_sum,← sum_add_distrib]
        refine sum_le_sum fun i _ => le_trans (add_le_add le_rfl ?_)
          (state_degree (x i ∘ r) (he i)).2
        simp only [Function.comp_apply]
        split
        · next h => simp [h.1,h.2,hk]
        exact Nat.zero_le _
      rw [hf,if_neg hr₀] at hi
      omega
    rw [hd,if_neg hs] at total
    have upper : (∑ i, m i) ≤ 3*q*2 + 2 * n 0 := by
      unfold n
      rw [mul_sum,show 3*q*2 = ∑ _ : Fin (3*q), 2 by simp,← sum_add_distrib]
      exact sum_le_sum fun i _ => (degree_bounds (x i ∘ r) (he i)).1
    have := counts s hs
    have := hm hs
    have hzero : n 0 = q := by omega
    refine ⟨hzero,by omega,?_⟩
    intro k hk
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    have hr' (k) : (∑ i, (x i (r k)).toNat) = 2*q := by
      rw [hf,if_neg]
      intro h
      have ht := card_pos.mpr (show (univ.image r ∩ D).Nonempty from
        ⟨r k,mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ k),h⟩⟩)
      rw [if_neg hs] at hd
      omega
    have hle : (∑ i, (x i (r 0)).toNat) + (∑ i, (x i (r j.succ)).toNat) +
        (∑ i, if cutState (x i ∘ r) = j.succ ∧ x i (r 0) = false then 1 else 0 : ℕ) ≤
        3*q + n 0 + ∑ i, if cutState (x i ∘ r) = j.succ ∧ x i (r 0) = true then 1 else 0 := by
      rw [show 3*q + n 0 = (∑ _ : Fin (3*q), 1) + n 0 by simp]
      unfold n
      simp only [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hh : x i (r 0) = x i (r j.succ) ↔
          cutState (x i ∘ r) = 0 ∨ cutState (x i ∘ r) = j.succ := state_same _ (he i) j
      have hne := Fin.succ_ne_zero j
      by_cases hz : cutState (x i ∘ r) = 0
      · simp only [hz,Ne.symm hne,↓reduceIte,false_and]
        have := Bool.toNat_le (x i (r 0))
        have := Bool.toNat_le (x i (r j.succ))
        omega
      rw [or_iff_right hz] at hh
      simp only [hz,← hh]
      cases x i (r 0) <;> cases x i (r j.succ) <;> decide
    rw [hr',hr',hzero] at hle
    omega

#print axioms root_counts
end RailBridge.Paired

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- The second new edge has color false. Every other interior edge and the first
new edge have color true in two thirds of the rows. This list also gives the
prescribed local differences and the root counts. -/
theorem Arms.comparison_rows (h : Arms g v p a) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0)
    {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u.val)
    (s : Fin 4) (A B : Rest v → Smaller g v)
    (hm : ∀ t, A t ∈ star (smooth g a) t ∧ B t ∈ star (smooth g a) t ∧ A t ≠ B t) :
    ∃ q : ℕ, 0 < q ∧ ∃ x : Fin (3*q) → Smaller g v → Bool,
      (∀ i, Parity (smooth g a) (x i)) ∧
      (∀ i, x i (.inl true) = false) ∧
      (∑ i, (x i (.inl false)).toNat) = 2*q ∧
      (∀ d, d ≠ .inl true → d ∉ star (smooth g a) u → (∑ i, (x i d).toNat) = 2*q) ∧
      (∀ t, t ≠ u → (∑ i, if x i (A t) = x i (B t) then 0 else 1 : ℕ) = 2*q) ∧
      (∀ d e, (∑ i, if x i d = x i e then 0 else 1 : ℕ) ≤ 2*q) ∧
      (let n : Fin 4 → ℕ := fun k => ∑ i,
          if cutState (x i ∘ (collapse g v p ∘ r)) = k then 1 else 0
       (s = 0 → n 1 = q ∧ n 2 = q ∧ n 3 = q) ∧
       (s ≠ 0 → n 0 = q ∧ n s = 0 ∧ ∀ a, a ≠ 0 →
         (∑ i, if cutState (x i ∘ (collapse g v p ∘ r)) = a ∧
           x i (collapse g v p (r 0)) = false then 1 else 0 : ℕ) ≤
          ∑ i, if cutState (x i ∘ (collapse g v p ∘ r)) = a ∧
           x i (collapse g v p (r 0)) = true then 1 else 0)) := by
  obtain ⟨D,hd,hv,hroot,ht,ho⟩ := h.omissions hg h6 hn u hu s
  let c := collapse g v p
  let k : Fin 4 := if s = 0 then 1 else s
  have hk : k ≠ 0 := by unfold k; split <;> first | decide | assumption
  have hrm (j) : r j ∈ star g u.val := hi ▸ mem_image_of_mem r (mem_univ j)
  have pick (t : Rest v) : ∃ d e, (d ∈ star g t.val ∧ e ∈ star g t.val ∧ d ≠ e) ∧
      (t = u → d = r 0 ∧ e = r k) ∧ (t ≠ u → c d = A t ∧ c e = B t) := by
    by_cases he : t = u
    · subst t
      exact ⟨r 0,r k,⟨hrm _,hrm _,hr.ne hk.symm⟩,fun _ => ⟨rfl,rfl⟩,fun hn => (hn rfl).elim⟩
    obtain ⟨ha,hb,hab⟩ := hm t
    rw [← h.local_image hl] at ha hb
    obtain ⟨d,hd,heq⟩ := mem_image.mp ha
    obtain ⟨e,he',heq'⟩ := mem_image.mp hb
    exact ⟨d,e,⟨hd,he',fun hde => hab (heq.symm.trans ((congrArg c hde).trans heq'))⟩,
      fun h' => (he h').elim,fun _ => ⟨heq,heq'⟩⟩
  choose L R hmem hhere hthere using pick
  obtain ⟨q,hq,x,hx,hf,hmark⟩ := h.marked_rows hg hl h6 hn D hd hv ht L R hmem
  have h0 : (∑ i, (x i (.inl false)).toNat) = 2*q := by
    simpa [h.at_arm,hv] using hf (p 0)
  have h1 : (∑ i, (x i (.inl true)).toNat) = 0 := by
    simpa [h.at_arm,hv] using hf (p 2)
  have all (d) : (∑ i, (x i d).toNat) = 0 ∨ (∑ i, (x i d).toNat) = 2*q := by
    rcases d with (_|_) | e
    · exact .inr h0
    · exact .inl h1
    have hh := hf e.val
    rw [collapse_keep] at hh
    rw [hh]
    split <;> simp
  refine ⟨q,hq,x,hx,fun i => by simpa using sum_eq_zero_iff.mp h1 i (mem_univ _),h0,
    ?_,?_,pair_count_le x all,?_⟩
  · rintro ((_ | _) | d) hd' he
    · exact h0
    · exact (hd' rfl).elim
    have hout : d.val ∉ D := fun hD => he ((keep_star a u d).mpr
      (ho d.val hD (by simp [star,d.property])))
    simpa [collapse_keep,hout] using hf d.val
  · intro t htu
    have hh := hmark t
    change (∑ i, if x i (c (L t)) = x i (c (R t)) then 0 else 1 : ℕ) = 2*q at hh
    rw [(hthere t htu).1,(hthere t htu).2] at hh
    exact hh
  · apply root_counts (fun i => x i ∘ c) r hr D s _ (.inl (by rwa [hi])) (fun j => hf (r j))
    · intro hs
      have hh := hmark u
      rw [(hhere u rfl).1,(hhere u rfl).2,show k = s from if_neg hs] at hh
      exact hh
    intro i
    have hi' := h.parity hl (hx i) u.val
    rw [← hi,sum_image hr.injOn] at hi'
    exact hi'

#print axioms Arms.comparison_rows
end
end RailBridge.Paired
