import UniformRank.Moments
import UniformRank.Quotient
import UniformRank.Reflection

/-!
# A single even coloring law for every price level

Start with the uniform law on all even colorings of a quartic graph.
Build a joint partition from the two component labels of every sample.
Only the original stars whose four edges survive contraction affect the fourth moment.
-/

namespace RailBridge.Paired
open Finset TSPRealTours FractionalCuts
open scoped Classical
noncomputable section

variable {V Q E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Q] [DecidableEq Q] {g : E → V × V} {f : V → Q}

omit [Fintype V] in
private theorem surviving_star (hg : Quartic g) (v : V) {A : E → Prop} [DecidablePred A]
    (i j k l : Subtype A) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h : i.val ∈ star g v ∧ j.val ∈ star g v ∧ k.val ∈ star g v ∧ l.val ∈ star g v) :
    (univ.filter fun e : Subtype A => e.val ∈ star g v).card = 4 := by
  let S := univ.filter fun e : Subtype A => e.val ∈ star g v
  have hle : S.card ≤ (star g v).card :=
    card_le_card_of_injOn Subtype.val (fun _ he => (mem_filter.mp he).2)
      Subtype.val_injective.injOn
  have hsub : {i,j,k,l} ⊆ S := by
    rintro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp [S,h.1,h.2.1,h.2.2.1,h.2.2.2]
  have hge := card_le_card hsub
  simp [hij,hik,hil,hjk,hjl,hkl] at hge
  exact le_antisymm (hle.trans_eq (hg.degree v)) hge

/-- A change of measure can exclude one of the four states at a root.
The comparison uses only the edges that survive the contraction. -/
theorem tilt_gain [Nontrivial Q] (hn : 4 ≤ Fintype.card V)
    (hg : Quartic g) (hs : SixCuts g) {A : E → Prop} [DecidablePred A]
    {a : Subtype A → Q × Q} {z : Q → ℕ} (hz : ∑ v, z v ≤ 4)
    (htrees : Connected a univ ∧ ∃ F : Fin 2 → Finset (Subtype A),
      (∀ j, Connected a (F j)) ∧ ∀ e, (univ.filter fun j => e ∈ F j).card ≤ 1)
    (hl : ∀ e, (a e).1 ≠ (a e).2) (hmin : ∀ v, 4 ≤ (star a v).card + z v)
    (hx : ∀ v w, v ≠ w → (star a v).card + z v = 4 → (star a w).card + z w = 4 →
      (star a v ∩ star a w).card ≤ 1)
    {q p : EvenColors g → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hq2 : ∀ e d : Subtype A, e ≠ d →
      ∑ i, q i * (shade (i.val e.val) * shade (i.val d.val)) = 0)
    {γ : ℝ} (hγ : 2/3 ≤ γ) (hγ' : γ ≤ 1)
    (hwt : ∀ i, p i = (2 - γ) * (1 / (Fintype.card (EvenColors g) : ℝ)) - (1 - γ) * q i)
    (hp : ∀ i, 0 ≤ p i)
    {L : EvenColors g × Bool → Q → Q}
    (he : ∀ (i : EvenColors g) b (e : Subtype A), i.val e.val = b →
      L (i,b) (a e).1 = L (i,b) (a e).2) :
    (∑ k, p k.1 * (((univ.image (L k)).card - 1 : ℕ) : ℝ)) ≤
      (1/4 - γ/524288) * Fintype.card (Subtype A) := by
  obtain ⟨hμ,hμ1,_,hμ2,hμ4,hu⟩ := even_sign_law hn hg hs
  let x (i : EvenColors g) (e : Subtype A) := i.val e.val
  let μ (_ : EvenColors g) := 1 / (Fintype.card (EvenColors g) : ℝ)
  let d (i : EvenColors g) (e : Subtype A) := shade (x i e)
  have hpair : ∀ e f, e ≠ f → ∑ i, μ i * (d i e * d i f) = 0 :=
    fun e f h => hμ2 _ _ (fun hh => h (Subtype.ext hh))
  have hp1 : ∑ i, p i = 1 := by
    simp only [hwt,sum_sub_distrib,← Finset.mul_sum,hq1,hμ1]
    ring
  have hint (F : EvenColors g → ℝ) :
      ∑ i, p i * F i = (2 - γ) * (∑ i, μ i * F i) - (1 - γ) * ∑ i, q i * F i := by
    simp only [hwt,sub_mul,mul_assoc,sum_sub_distrib,← Finset.mul_sum,μ]
  have hp2 (e f : Subtype A) (hne : e ≠ f) : ∑ i, p i * (d i e * d i f) = 0 := by
    rw [hint,hpair e f hne]
    have hq' : (∑ i, q i * (d i e * d i f)) = 0 := hq2 e f hne
    rw [hq']; ring
  have hnp (v) : 0 < (star a v).card := by
    obtain ⟨w,hw⟩ := exists_ne v
    apply card_pos.mpr
    by_contra hh
    have h := htrees.1 (fun t => decide (t = v))
      (fun e _ => by
        by_contra he
        exact hh ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩) w v
    exact hw (by simpa using h)
  have hsimple := hs.simple hg hn
  let S (v : V) := univ.filter fun e : Subtype A => e.val ∈ star g v
  let A' := univ.filter fun v => (S v).card = 4
  refine strict_trace (l := L) (x := x) (p := p) (q := μ) (A := A') (S := S)
    hz htrees hl hmin hnp hx hp hp1 hp2 hμ1 hpair hγ hγ' ?_ ?_
    (fun _ hv => (mem_filter.mp hv).2) ?_ ?_ ?_ he
  · intro i j b
    have h4 (k l s t : Subtype A) :
        (∀ u, d u k * d u l * d u s * d u t = 1) ∨
        ∑ u, μ u * (d u k * d u l * d u s * d u t) = 0 := by
      rcases four_character (g := g) k.val l.val s.val t.val with h|h
      · exact .inl h
      · right
        dsimp only [μ,d,x]
        rw [← Finset.mul_sum,h,mul_zero]
    let F (u) := (∑ k, b k * d u k * (d u j - d u i)) ^ 2
    have ht : ∑ u, q u * F u ≤ 2 * ∑ u, μ u * F u := slice_square (p := μ) (d := d)
      hμ1 hq hq1 (fun _ _ => shade_square _) hpair hq2 h4 i j b
    have hnF : 0 ≤ ∑ u, μ u * F u := sum_nonneg fun u _ => mul_nonneg (hμ u) (sq_nonneg _)
    change ∑ u, μ u * F u ≤ 3 / 2 * ∑ u, p u * F u
    rw [hint]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hγ'),
      mul_le_mul_of_nonneg_right hγ hnF]
  · intro i j k l
    let F u := d u i * d u j * d u k * d u l
    have hle : ∑ u, q u * F u ≤ 1 := by
      refine le_trans (sum_le_sum ?_) hq1.le
      intro u _
      refine mul_le_of_le_one_right (hq u) ?_
      unfold F d
      cases x u i <;> cases x u j <;> cases x u k <;> cases x u l <;> norm_num [shade]
    change γ - 1 ≤ ∑ u, p u * F u
    rw [hint]
    have h4 : 0 ≤ ∑ u, μ u * F u := hμ4 i.val j.val k.val l.val
    linarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hγ'),
      mul_nonneg (show 0 ≤ 2 - γ by linarith) h4]
  · intro e
    have hsub : (A'.filter fun v => e ∈ S v) ⊆ {(g e.val).1,(g e.val).2} := by
      intro v hv
      have hv' := (mem_filter.mp (mem_filter.mp hv).2).2
      by_cases h : (g e.val).1 = v
      · exact mem_insert.mpr (.inl h.symm)
      · exact mem_insert.mpr (.inr (mem_singleton.mpr (by
          exact Eq.symm (by simpa [star,h] using hv'))))
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans_eq (by simp))
  · intro i j hne
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨hiv,hjv⟩ := (mem_filter.mp hv).2
    obtain ⟨hiw,hjw⟩ := (mem_filter.mp hw).2
    exact Classical.byContradiction fun hvw =>
      hne (Subtype.ext (card_le_one.mp (hsimple v w hvw) _
      (mem_inter.mpr ⟨(mem_filter.mp hiv).2,(mem_filter.mp hiw).2⟩) _
      (mem_inter.mpr ⟨(mem_filter.mp hjv).2,(mem_filter.mp hjw).2⟩)))
  · intro i j k l hij hik hil hjk hjl hkl
    refine (hu i.val j.val k.val l.val (Subtype.val_injective.ne hij)
      (Subtype.val_injective.ne hik) (Subtype.val_injective.ne hil)
      (Subtype.val_injective.ne hjk) (Subtype.val_injective.ne hjl)
      (Subtype.val_injective.ne hkl)).trans ?_
    simp only [A',sum_filter,S,mem_filter,mem_univ,true_and]
    refine sum_congr rfl fun v _ => ?_
    split
    next hv =>
      rw [if_pos (surviving_star hg v i j k l hij hik hil hjk hjl hkl hv)]
    next hv => simp [hv]


private theorem labels_gain [Nonempty Q] (hn : 4 ≤ Fintype.card V)
    (hg : Quartic g) (hs : SixCuts g) (hf : Function.Surjective f)
    {L : EvenColors g × Bool → Q → Q}
    (he : ∀ (i : EvenColors g) b (e : Between g f), i.val e.val = b →
      L (i,b) (f (g e.val).1) = L (i,b) (f (g e.val).2)) :
    (∑ k, (1 / (Fintype.card (EvenColors g) : ℝ)) *
      (((univ.image (L k)).card - 1 : ℕ) : ℝ)) ≤
      (1/4 - 1/524288) * Fintype.card (Between g f) := by
  obtain ⟨hp,hp1,_,hp2,hp4,hu⟩ := even_sign_law hn hg hs
  let x (i : EvenColors g) (e : Between g f) := i.val e.val
  let p (_ : EvenColors g) := 1 / (Fintype.card (EvenColors g) : ℝ)
  have hpair : ∀ e d, e ≠ d → ∑ i, p i * (shade (x i e) * shade (x i d)) = 0 :=
    fun e d h => hp2 _ _ (fun hh => h (Subtype.ext hh))
  by_cases hQ : Fintype.card Q ≤ 2
  · exact small_trace (l := L) hQ (contract_cuts hg hf) hp hp1 hpair he
  have hsimple := hs.simple hg hn
  obtain ⟨hcut,hmin,hx⟩ := contract_atom hg hs hsimple hf (by omega)
  haveI : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact tilt_gain (p := p) (q := p) (γ := 1) (z := fun _ => 0) hn hg hs
    (by simp) (two_connections hcut) (fun e => e.property) hmin hx hp hp1 hpair
    (by norm_num) le_rfl (by intro i; norm_num [p]) hp he

/-- Choose an even coloring uniformly. The same law works for all sets of paid edges. -/
theorem uniform_atom_bound (hn : 4 ≤ Fintype.card V) (hg : Quartic g) (hs : SixCuts g) :
    PartitionBounds (fun _ => g)
      (fun k : EvenColors g × Bool => color k.1.val k.2)
      (fun _ => 1 / (Fintype.card (EvenColors g) : ℝ))
      (fun _ => 1/4 - 1/524288) := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  intro P l he
  obtain ⟨Q,_,_,_,f,L,hf,hcard,hL,hP⟩ := common_labels g P l
    (fun k e h => he k e (.inr h))
  have hh := labels_gain (L := L) hn hg hs hf (by
    intro i b e h
    exact hL (i,b) _ _ (he (i,b) e.val (.inl (mem_filter.mpr ⟨mem_univ _,h⟩))))
  simp only [hcard] at hh
  refine hh.trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  have hB : Fintype.card (Between g f) ≤ P.card := by
    unfold Between
    rw [Fintype.card_subtype]
    exact hP
  exact_mod_cast hB

/-- One mixture of tours has the same strict improvement for every symmetric metric. -/
theorem uniform_atom_tours [Nontrivial V] (r : V) (hn : 4 ≤ Fintype.card V)
    (hg : Quartic g) (hs : SixCuts g) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        (3/2 - 1/262144) * objective c (graphPoint 4 g) := by
  obtain ⟨hp,hp1,hx,_⟩ := even_sign_law hn hg hs
  let T (k : EvenColors g × Bool) := color k.1.val k.2
  have hu (i : EvenColors g) (e : E) : ∃! b, e ∈ T (i,b) :=
    ⟨i.val e,by simp [T,color],fun b hb => (mem_filter.mp hb).2.symm⟩
  obtain ⟨A,_,q,l,hq,hq1,hl,hc⟩ := color_partition_mixture (T := T) r
    (connected_of_four_cuts hg.cuts) hp hp1 hu (fun k => even_color (hx k.1) hg k.2)
    (uniform_atom_bound hn hg hs)
  refine ⟨A,inferInstance,q,l,hq,hq1,hl,?_⟩
  intro c cs cz cn ct
  refine (hc c cs cz cn ct).trans_eq ?_
  rw [graphPoint_cost _ _ _ cs,← Finset.mul_sum,Fintype.card_bool]
  push_cast
  ring

#print axioms uniform_atom_bound
#print axioms uniform_atom_tours

end
end RailBridge.Paired
