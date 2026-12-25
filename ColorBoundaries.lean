import CycleRank
import TwoShoreRank

/-!
# The cuts of the two color partitions

A paid edge belongs to its own color. It can cross parts only in the other
color. A component that has a color edge contains a circuit after the root
returns. The other components each have a monochrome representative.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {K k : ℕ}

/-- Count a boundary of size d as a signed deficit of K − d.
The allowance for the family is K − 4 − 4k. -/
def CircuitCuts (G : E → V × V) (u : V) (K k : ℕ) : Prop :=
  ∀ L : Finset (Finset V), 2 ≤ L.card → (L : Set (Finset V)).PairwiseDisjoint id →
    (∀ A ∈ L, u ∉ A ∧ Joins G univ A ∧ ∃ X, Circuit G X ∧ vertices G X ⊆ insert u A) →
    K * L.card + 4 * k + 4 ≤ (∑ A ∈ L, (border G A).card) + K

omit [Fintype V] [DecidableEq E] in
theorem part_four (hg : Quartic g) {B : Finset V} (hb : B.Nonempty) :
    4 ≤ (border g (B.image some)).card := by
  obtain ⟨v,hv⟩ := hb
  rw [card_border_eq_boundary]
  exact hg.cuts _ ⟨some v,none,by simp [hv]⟩

private theorem active_cuts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : CircuitCuts g none K k) (o : V) {x : E → Bool} (hx : Parity g x) (b : Bool)
    (P : Finset E) :
    let T := clusters (interior g o) (univ \ (P \ color x b)) univ
    let L := T.parts.filter fun A => ∃ v ∈ A, (color x b ∩ star g (some v)).Nonempty
    2 ≤ L.card → K * L.card + 4 * k + 4 ≤ (∑ A ∈ L, (border g (A.image some)).card) + K := by
  intro T L hL
  let U (A : Finset V) := A.image some
  have hi : Function.Injective U := image_injective (Option.some_injective V)
  have hpart (e : E) (he : e ∈ color x b) :
      T.part (interior g o e).1 = T.part (interior g o e).2 := by
    symm
    apply T.part_eq_of_mem (T.part_mem.mpr (mem_univ _))
    exact mem_part.mpr ⟨mem_univ _,mem_univ _,fun _ hf =>
      hf e (by simp [inside,he])⟩
  have h := hc (L.image U) (by rwa [card_image_of_injective _ hi]) (by
    intro A hA B hB hne
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hA
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hB
    have hd := T.disjoint (mem_filter.mp hs).1 (mem_filter.mp hr).1
      (fun h => hne (congrArg U h))
    refine disjoint_left.mpr ?_
    rintro (_|v) hv hw <;> simp [U] at hv hw
    exact disjoint_left.mp hd hv hw) (by
      intro B hB
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
      obtain ⟨ha,v,hv,hb⟩ := mem_filter.mp hA
      obtain ⟨X,_,hX,hx'⟩ := circuit_of_color hg hl hx o b T.part hpart v hb
      refine ⟨by simp [U],?_,X,hX,?_⟩
      · intro i hi j hj y hy
        obtain ⟨i',hi',rfl⟩ := mem_image.mp hi
        obtain ⟨j',hj',rfl⟩ := mem_image.mp hj
        refine (mem_clusters.mp ha).2.2.1 _ hi' _ hj' (y ∘ some) ?_
        intro d hd
        have he := (mem_inside.mp (mem_inter.mp hd).2)
        rcases heq : g d with ⟨_|p,_|q⟩ <;> simp [heq,interior] at he ⊢
        exact by simpa [heq] using hy d (by simp [heq,U,he])
      rintro (_|i) hiyo
      · exact mem_insert_self _ _
      have hpart' := (hx' _ hiyo).trans (T.part_eq_of_mem ha hv)
      exact mem_insert_of_mem (mem_image_of_mem some
        (hpart' ▸ T.mem_part_self.mpr (mem_univ i))))
  rwa [card_image_of_injective _ hi,sum_image hi.injOn] at h

private theorem color_boundary (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : CircuitCuts g none K k) (hK : 4 ≤ K) (o : V) {x : E → Bool} (hx : Parity g x) (b : Bool)
    (P : Finset E) (f : V → V)
    (hf : ∀ e, e ∈ color x b ∨ e ∉ P → f (interior g o e).1 = f (interior g o e).2)
    (r : Finset V → V) (hr : ∀ B ∈ (clusters (interior g o) (univ \ P) univ).parts, r B ∈ B) :
    let Q := clusters (interior g o) (univ \ P) univ
    let M := (Q.parts.filter fun B => ¬ (color x b ∩ star g (some (r B))).Nonempty).card
    let D := (univ.image f).card - 1
    let p := (P \ color x b).card
    2 * D ≤ p ∧ K * D ≤ (K - 4) * M + 2 * p ∧
      (D ≤ M ∨ K * D + 4 * k ≤ (K - 4) * M + 2 * p) := by
  intro Q M D p
  let R := P \ color x b
  let T := clusters (interior g o) (univ \ R) univ
  let L := T.parts.filter fun A => ∃ v ∈ A, (color x b ∩ star g (some v)).Nonempty
  have hL : L ⊆ T.parts := filter_subset _ _
  have hM : (T.parts \ L).card ≤ M := by
    let S := Q.parts.filter fun B => ¬ (color x b ∩ star g (some (r B))).Nonempty
    suffices T.parts \ L ⊆ S.image (fun B => T.part (r B)) from
      (card_le_card this).trans card_image_le
    intro A hA
    obtain ⟨ha,hna⟩ := mem_sdiff.mp hA
    obtain ⟨v,hv⟩ := T.nonempty_of_mem_parts ha
    have hq := Q.part_mem.mpr (mem_univ v)
    have hq' := (mem_part.mp (hr _ hq)).2.2
    have ht : r (Q.part v) ∈ T.part v := by
      refine mem_part.mpr ⟨mem_univ _,mem_univ _,fun y hy => hq' y ?_⟩
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_inter.mp he
      exact hy _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun her =>
        (mem_sdiff.mp h₁).2 (mem_sdiff.mp her).1⟩,h₂⟩)
    rw [T.part_eq_of_mem ha hv] at ht
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hq,fun h =>
      hna (mem_filter.mpr ⟨ha,_,ht,h⟩)⟩,T.part_eq_of_mem ha ht⟩
  have hd : (univ.image f).card ≤ T.parts.card := by
    let s (A) := f (if h : A ∈ T.parts then (T.nonempty_of_mem_parts h).choose else o)
    suffices univ.image f ⊆ T.parts.image s from (card_le_card this).trans card_image_le
    intro j hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    have ht := T.part_mem.mpr (mem_univ v)
    refine mem_image.mpr ⟨T.part v,ht,?_⟩
    unfold s
    rw [dif_pos ht]
    have he := (mem_part.mp (T.nonempty_of_mem_parts ht).choose_spec).2.2
    have hh := he (fun u => decide (f u = f v)) fun e h =>
      congrArg (fun y => decide (y = f v)) (hf e (by
        have h' := (mem_sdiff.mp (mem_inter.mp h).1).2
        by_cases h₁ : e ∈ color x b
        · exact .inl h₁
        exact .inr fun h₂ => h' (mem_sdiff.mpr ⟨h₂,h₁⟩)))
    simpa using hh
  let d (B : Finset V) := (border g (B.image some)).card
  have hbound : (∑ B ∈ T.parts, d B) ≤ 2 * p + 4 := interior_partition_boundary hg o R
  have hfour (S : Finset (Finset V)) (hS : S ⊆ T.parts) : S.card * 4 ≤ ∑ B ∈ S, d B := by
    simpa [smul_eq_mul] using sum_le_sum (s := S) fun B hB =>
      part_four hg (T.nonempty_of_mem_parts (hS hB))
  have hall := (hfour _ (Subset.refl _)).trans hbound
  have h0 := card_sdiff_add_card_eq_card hL
  have hn : 0 < (univ.image f).card := card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ o)⟩
  have he (i : ℕ) : K * i = (K - 4) * i + i * 4 := by
    rw [mul_comm i,← add_mul,Nat.sub_add_cancel hK]
  refine ⟨by omega,?_⟩
  by_cases h : 2 ≤ L.card
  · have hc' : K * L.card + 4 * k + 4 ≤ (∑ A ∈ L, d A) + K := active_cuts hg hl hc o hx b P h
    have h' := hfour (T.parts \ L) sdiff_subset
    rw [← sum_sdiff hL] at hbound
    have hn' := Nat.mul_le_mul_left K (show D + 1 ≤ T.parts.card by unfold D; omega)
    rw [← h0,mul_add,mul_one,mul_add,he (T.parts \ L).card] at hn'
    have hmn := Nat.mul_le_mul_left (K - 4) hM
    have hb : K * D + 4 * k ≤ (K - 4) * M + 2 * p := by omega
    exact ⟨by omega,.inr hb⟩
  have hdm : D ≤ M := by unfold D; omega
  refine ⟨?_,.inl hdm⟩
  rw [he]
  have := Nat.mul_le_mul_left (K - 4) hdm
  omega

/-- Each paid edge can cross parts only in the color that omits it.
The extra term applies if at least one color has two active parts. -/
theorem row_boundary (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : CircuitCuts g none K k) (hK : 4 ≤ K) (o : V) {x : E → Bool} (hx : Parity g x)
    (P : Finset E) (f : Bool → V → V)
    (hf : ∀ b e, e ∈ color x b ∨ e ∉ P → f b (interior g o e).1 = f b (interior g o e).2)
    (r : Finset V → V) (hr : ∀ B ∈ (clusters (interior g o) (univ \ P) univ).parts, r B ∈ B)
    (a : V → E) (ha : ∀ v, a v ∈ star g (some v)) :
    let Q := clusters (interior g o) (univ \ P) univ
    let M := ∑ B ∈ Q.parts, if ∀ e ∈ star g (some (r B)), x e = x (a (r B)) then (1:ℝ) else 0
    let D := ∑ b, (((univ.image (f b)).card - 1 : ℕ) : ℝ)
    2 * D ≤ P.card ∧ (D ≤ M ∨ K * D + 4 * k ≤ ((K:ℝ) - 4) * M + 2 * P.card) := by
  intro Q M D
  let R (b) := P \ color x b
  let S (b) := Q.parts.filter fun B => ¬ (color x b ∩ star g (some (r B))).Nonempty
  have h₁ := color_boundary hg hl hc hK o hx false P (f false) (hf false) r hr
  have h₂ := color_boundary hg hl hc hK o hx true P (f true) (hf true) r hr
  have hP : (R false).card + (R true).card = P.card := by
    rw [← card_union_of_disjoint (show Disjoint (R false) (R true) from
      disjoint_left.mpr fun e => by cases h : x e <;> simp [R,color,h])]
    congr 1
    ext e
    cases h : x e <;> simp [R,color,h]
  have hm : (∑ b, ((S b).card : ℝ)) ≤ M := by
    simp only [S,← sum_boole]
    rw [sum_comm]
    exact sum_le_sum fun B _ => by
      simpa only [ite_not,mul_zero,sub_zero,one_mul,zero_add] using
        two_labels (r B) _ (ha _) 0 (by norm_num) x
  let d b := (univ.image (f b)).card - 1
  let m := (S true).card + (S false).card
  have h : 2 * (d true + d false) ≤ P.card ∧
      (d true + d false ≤ m ∨ K * (d true + d false) + 4 * k ≤ (K - 4) * m + 2 * P.card) := by
    dsimp only at h₁ h₂
    unfold d m S Q
    unfold R at hP
    rw [mul_add K,mul_add (K - 4)]
    omega
  have he : D = ((d true + d false : ℕ) : ℝ) := by simp [D,Fintype.sum_bool,d]
  have hm' : (m : ℝ) ≤ M := by simpa [Fintype.sum_bool,m] using hm
  rw [he]
  refine ⟨by exact_mod_cast h.1,?_⟩
  rcases h.2 with hh|hh
  · exact .inl (le_trans (by exact_mod_cast hh) hm')
  have hK' : (0:ℝ) ≤ K - (4:ℝ) := sub_nonneg.mpr (by exact_mod_cast hK)
  refine .inr (le_trans (b := ((K:ℝ) - 4) * m + 2 * P.card) ?_ (by gcongr))
  rw [← Nat.cast_ofNat (n := 4),← Nat.cast_sub hK]
  exact_mod_cast hh

#print axioms row_boundary

private theorem row_interpolation {D M p h k K : ℝ} (hK : 0 ≤ K - 4)
    (hh : 0 ≤ h) (hhp : h ≤ p) (hhk : h ≤ 2 * k) (hm : 0 ≤ M)
    (hD : 2 * D ≤ p) (hr : D ≤ M ∨ K * D + 4 * k ≤ (K - 4) * M + 2 * p) :
    K * p * D + 2 * p * h ≤ ((K - 4) * p + 4 * h) * M + 2 * p ^ 2 := by
  have hp := hh.trans hhp
  rcases hr with hr|hr
  · linarith only [mul_nonneg (sub_nonneg.mpr hhp) (sub_nonneg.mpr hD),
      mul_le_mul_of_nonneg_left hr (show 0 ≤ (K - 4) * p + 4 * h by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hr hp,mul_le_mul_of_nonneg_left hhk hp,
    mul_nonneg hh hm]

variable {I : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool}

theorem free_part_count (hg : Quartic g) (o : V) (P : Finset E) :
    let Q := clusters (interior g o) (univ \ P) univ
    2 * ((Q.parts.card : ℝ) - 1) ≤ P.card := by
  intro Q
  have hq := (sum_le_sum (s := Q.parts) fun B hB =>
    part_four hg (Q.nonempty_of_mem_parts hB)).trans (interior_partition_boundary hg o P)
  rw [sum_const,smul_eq_mul] at hq
  have hq' : (Q.parts.card : ℝ) * 4 ≤ 2 * P.card + 4 := by exact_mod_cast hq
  linarith only [hq']

/-- The representative at a second prescribed star has zero monochrome
mass. This saves one unit in the sum over the exceptional parts. -/
theorem level_boundary_rank (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : CircuitCuts g none K k) (hK : 12 ≤ K) (o : V) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hx : ∀ i, Parity g (x i)) (a : V → E) (ha : ∀ v, a v ∈ star g (some v))
    (m : V → ℝ)
    (hm : ∀ v, (∑ i, if ∀ e ∈ star g (some v), x i e = x i (a v) then p i else 0) ≤ m v)
    (P : Finset E) (f : I × Bool → V → V)
    (hf : ∀ i e, e ∈ color (x i.1) i.2 ∨ e ∉ P →
      f i (interior g o e).1 = f i (interior g o e).2)
    (r : Finset V → V) (hr : ∀ B ∈ (clusters (interior g o) (univ \ P) univ).parts, r B ∈ B)
    (hrate : let Q := clusters (interior g o) (univ \ P) univ
      3 * ((K:ℝ) - 4) * (∑ B ∈ Q.parts, m (r B)) ≤
        (K - (12:ℝ)) * (Q.parts.card - (1:ℝ)) + 8 * k ∧
      6 * (∑ B ∈ Q.parts, m (r B)) ≤ max 1 (2 * ((Q.parts.card : ℝ) - 1))) :
    (∑ i, p i.1 * (((univ.image (f i)).card - 1 : ℕ) : ℝ)) ≤ ∑ _ ∈ P, (1:ℝ)/6 := by
  let Q := clusters (interior g o) (univ \ P) univ
  let Z (i : I) (B : Finset V) := ∀ e ∈ star g (some (r B)), x i e = x i (a (r B))
  let M (i : I) := ∑ B ∈ Q.parts, if Z i B then (1:ℝ) else 0
  let D (i : I) := ∑ b : Bool, (((univ.image (f (i,b))).card - 1 : ℕ) : ℝ)
  have hrow (i : I) : 2 * D i ≤ P.card ∧ (D i ≤ M i ∨
      K * D i + 4 * k ≤ ((K:ℝ) - 4) * M i + 2 * P.card) :=
    row_boundary hg hl hc (by omega) o (hx i) P (fun b => f (i,b)) (fun b => hf (i,b)) r hr a ha
  rw [Fintype.sum_prod_type,sum_const,nsmul_eq_mul]
  simp only [← mul_sum]
  change (∑ i, p i * D i) ≤ (P.card : ℝ) * (1/6)
  by_cases hP : P.card = 0
  · rw [hP,Nat.cast_zero,zero_mul]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i) (by
      have h := (hrow i).1
      rw [hP,Nat.cast_zero] at h
      linarith)
  have hn : (1:ℝ) ≤ P.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hP
  have hsize : 2 * ((Q.parts.card : ℝ) - 1) ≤ P.card := free_part_count hg o P
  let h := min (P.card : ℝ) (2 * k)
  have hh : 0 ≤ h := by unfold h; positivity
  have hhp : h ≤ P.card := min_le_left _ _
  have hK' : (0:ℝ) ≤ K - (12:ℝ) := sub_nonneg.mpr (by exact_mod_cast hK)
  have hK4 : (0:ℝ) < K - (4:ℝ) := by linarith only [hK']
  have hm' : 6 * ((K:ℝ) - 4) * (∑ i, p i * M i) ≤
      (K - (12:ℝ)) * P.card + 8*h := by
    have h₁ : (∑ i, p i * M i) ≤ ∑ B ∈ Q.parts, m (r B) := by
      simp only [M,mul_sum,mul_ite,mul_zero,mul_one]
      rw [sum_comm]
      exact sum_le_sum fun B _ => hm _
    have h₂ := hrate.1
    have h₃ := hrate.2.trans (max_le hn hsize)
    change 3 * ((K:ℝ) - 4) * (∑ B ∈ Q.parts, m (r B)) ≤
      (K - (12:ℝ)) * (Q.parts.card - (1:ℝ)) + 8 * k at h₂
    change 6 * (∑ B ∈ Q.parts, m (r B)) ≤ P.card at h₃
    have he := mul_le_mul_of_nonneg_left h₁ hK4.le
    unfold h
    rw [min_def]
    split
    · linarith only [he,mul_le_mul_of_nonneg_left h₃ hK4.le]
    linarith only [he,h₂,mul_le_mul_of_nonneg_left hsize hK']
  have hsum := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (row_interpolation hK4.le hh hhp (min_le_right _ _)
      (show 0 ≤ M i from sum_nonneg fun _ _ => by split <;> norm_num)
      (hrow i).1 (hrow i).2) (hp i)
  simp only [mul_add,mul_left_comm (p _) ((K:ℝ) * P.card),
    mul_left_comm (p _) (((K:ℝ) - 4) * P.card + 4 * h),sum_add_distrib,← mul_sum,← sum_mul,
    hs,one_mul] at hsum
  have hpos : (0:ℝ) < P.card := lt_of_lt_of_le zero_lt_one hn
  have hK0 : (0:ℝ) < K := by linarith only [hK']
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((K:ℝ)-4) * K * P.card by positivity)
  linarith only [mul_le_mul_of_nonneg_left hsum hK4.le,
    mul_le_mul_of_nonneg_left hm' (show 0 ≤ ((K:ℝ)-4) * P.card + 4 * h by positivity),
    mul_le_mul_of_nonneg_left hhp hh]

#print axioms level_boundary_rank

omit [Fintype E] [DecidableEq E] in
/-- Use the prescribed vertex as representative of its own part. -/
theorem boundary_representatives (Q : Finpartition (univ : Finset V)) (o : V) (t : Option V)
    (hK : t = none → K = 20)
    (m : V → ℝ) (hm : ∀ v, m v ≤ 1/3) (hz : ∀ v, some v = t → m v = 0)
    (he : ∀ r : Finset V → V, (∀ B ∈ Q.parts, r B ∈ B) →
      (∑ B ∈ Q.parts, max (3 * ((K:ℝ) - 4) * m (r B) - (K - (12:ℝ))) 0) ≤
        (if t = none then 0 else 16)) :
    ∃ r : Finset V → V, (∀ B ∈ Q.parts, r B ∈ B) ∧
      3 * ((K:ℝ) - 4) * (∑ B ∈ Q.parts, m (r B)) ≤
        (K - (12:ℝ)) * (Q.parts.card - (1:ℝ)) + 8 * (if t = none then 1 else 2 : ℕ) ∧
      6 * (∑ B ∈ Q.parts, m (r B)) ≤ max 1 (2 * ((Q.parts.card : ℝ) - 1)) := by
  let v := t.getD o
  let r (B : Finset V) := if v ∈ B then v else if h : B ∈ Q.parts then
    (Q.nonempty_of_mem_parts h).choose else o
  have hr (B) (hB : B ∈ Q.parts) : r B ∈ B := by
    by_cases h : v ∈ B
    · simp [r,h]
    simp only [r,h,hB,↓reduceIte]
    exact (Q.nonempty_of_mem_parts hB).choose_spec
  refine ⟨r,hr,?_⟩
  have hq : 1 ≤ (Q.parts.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨_,Q.part_mem.mpr (mem_univ v)⟩ : 0 < Q.parts.card)
  have hex (S : Finset (Finset V)) (hS : S ⊆ Q.parts) :
      3 * ((K:ℝ) - 4) * (∑ B ∈ S, m (r B)) - S.card * (K - (12:ℝ)) ≤
        (if t = none then 0 else 16) := by
    refine le_trans ?_ (he r hr)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS
      (fun _ _ _ => le_max_right _ _))
    simpa only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_sub (S.card:ℝ)] using
      sum_le_sum (s := S) fun B _ => le_max_left (3 * ((K:ℝ)-4) * m (r B) - (K - (12:ℝ))) 0
  by_cases ht : t = none
  · have hn := hex _ (Subset.refl _)
    simp only [if_pos ht,hK ht,Nat.cast_ofNat,Nat.cast_one] at hn ⊢
    constructor
    · linarith
    by_cases h : Q.parts.card = 1
    · exact le_max_of_le_left (by rw [h,Nat.cast_one] at hn; linarith)
    have h₂ : (2:ℝ) ≤ Q.parts.card := by
      have h₁ : 1 ≤ Q.parts.card := by exact_mod_cast hq
      exact_mod_cast (show 2 ≤ Q.parts.card by omega)
    exact le_max_of_le_right (by linarith)
  let S := Q.parts.erase (Q.part v)
  have h₁ := hex S (erase_subset _ _)
  have h₂ := sum_le_sum (s := S) fun B _ => hm (r B)
  have hv : some v = t := by cases t <;> simp_all only [v,Option.getD,not_true_eq_false]
  have hsum : (∑ B ∈ S, m (r B)) = ∑ B ∈ Q.parts, m (r B) := by
    have hr' : r (Q.part v) = v := if_pos (Q.mem_part_self.mpr (mem_univ v))
    simpa only [S,hr',hz v hv,add_zero] using
      sum_erase_add Q.parts (fun B => m (r B)) (Q.part_mem.mpr (mem_univ v))
  have hcard : (S.card : ℝ) = Q.parts.card - (1:ℝ) := by
    rw [show S.card = _ from card_erase_of_mem (Q.part_mem.mpr (mem_univ v)),
      Nat.cast_sub (by exact_mod_cast hq),Nat.cast_one]
  rw [sum_const,nsmul_eq_mul] at h₂
  simp only [if_neg ht,Nat.cast_ofNat,hsum,hcard] at h₁ h₂ ⊢
  exact ⟨by linarith,le_max_of_le_right (by linarith)⟩

#print axioms boundary_representatives
end
end RailBridge.Paired
