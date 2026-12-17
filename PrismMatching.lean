import NullMoments
import PrismPrice
import SquareCompact

/-!
Top-layer edges connect the tight prism face to a matching constraint.
-/

namespace PrismMatching

open Finset LiteralLifting Localizing SubtourSquares PrismSigned PrismPrice LiftedSubtour

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The top-layer edges in the order of their column names. -/
def topEdges : Finset (P I × P I) :=
  ((univ : Finset (I × I)).filter fun e => e.1 < e.2).image
    fun e => ((e.1,true),(e.2,true))

/-- Two arcs conflict when they have the same endpoint. -/
def Conflicting (e f : P I × P I) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

private theorem mem_topEdges {e : P I × P I} (he : e ∈ topEdges (I := I)) :
    e.1.2 = true ∧ e.2.2 = true ∧ e.1.1 < e.2.1 := by
  rw [topEdges,mem_image] at he
  obtain ⟨a,ha,rfl⟩ := he
  simpa using (mem_filter.mp ha).2

/-- Too many top-layer edges contain two different edges that conflict. -/
theorem exists_conflicting {k : ℕ} (hcard : Fintype.card I = 2 * k + 1)
    {B : Finset (P I × P I)} (hB : B ⊆ topEdges (I := I))
    (hBcard : B.card = k + 1) :
    ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ Conflicting e f := by
  by_contra hn
  let endpoint : B × Bool → I := fun eb => if eb.2 then eb.1.1.1.1 else eb.1.1.2.1
  have hinj : Function.Injective endpoint := by
    rintro ⟨e,be⟩ ⟨f,bf⟩ hef
    have hedge : e = f := by
      by_contra hne
      have heTop := mem_topEdges (hB e.property)
      have hfTop := mem_topEdges (hB f.property)
      have hconf : Conflicting (e : P I × P I) (f : P I × P I) := by
        cases be <;> cases bf <;> simp only [endpoint,Bool.false_eq_true,↓reduceIte] at hef
        · exact Or.inr (Or.inr (Or.inr (Prod.ext hef (heTop.2.1.trans hfTop.2.1.symm))))
        · exact Or.inr (Or.inr (Or.inl (Prod.ext hef (heTop.2.1.trans hfTop.1.symm))))
        · exact Or.inr (Or.inl (Prod.ext hef (heTop.1.trans hfTop.2.1.symm)))
        · exact Or.inl (Prod.ext hef (heTop.1.trans hfTop.1.symm))
      have hvalne : (e : P I × P I) ≠ (f : P I × P I) :=
        fun hval => hne (Subtype.ext hval)
      exact hn ⟨e,e.property,f,f.property,hvalne,hconf⟩
    subst f
    have hbool : be = bf := by
      cases be <;> cases bf <;> simp only [endpoint,Bool.false_eq_true,↓reduceIte] at hef ⊢
      · exact ((mem_topEdges (hB e.property)).2.2.ne hef.symm).elim
      · exact ((mem_topEdges (hB e.property)).2.2.ne hef).elim
    exact Prod.ext rfl hbool
  have hle := Fintype.card_le_of_injective endpoint hinj
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,hBcard,hcard] at hle
  omega

/-- The total vertical defect bounds each moment with a missing vertical edge. -/
theorem vertical_slack {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (i : I) {S : Finset (P I × P I)} (hS : S.card ≤ 2*d) :
    |m S - m (insert ((i,true),(i,false)) S)| ≤ vertGapSum (baseProj m) := by
  let v : P I × P I := ((i,true),(i,false))
  calc
    _ ≤ m ∅ - m (insert v ∅) := (psd_sub_insert h.psd v).abs_le_empty hS
    _ = 1 - baseProj m (i,true) (i,false) := by simp [h.norm,v,baseProj]
    _ ≤ vertGapSum (baseProj m) :=
      single_le_sum (f := fun j => 1 - baseProj m (j,true) (j,false))
        (fun j _ => sub_nonneg.mpr (h.signed.base.le_q (j,true) (j,false))) (mem_univ i)

private theorem top_pair_le {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 1 ≤ d)
    {i j l : I} (hil : i ≠ l) (hjl : j ≠ l) :
    m {((i,true),(j,true)),((i,true),(l,true))} ≤ vertGapSum (baseProj m) := by
  let a : P I × P I := ((i,true),(j,true))
  let b : P I × P I := ((i,true),(l,true))
  let z : P I := (i,false)
  have hrow := h.row_sum {a} (by simp; omega) (i,true)
  have hnonneg (w : P I) : 0 ≤ m (insert ((i,true),w) {a}) :=
    psd_nonneg h.psd ((card_insert_le _ _).trans (by simp; omega))
  have hmissing : m {a} - m (insert ((i,true),z) {a}) ≤ vertGapSum (baseProj m) :=
    (le_abs_self _).trans (vertical_slack h i (by simp; omega))
  have ha : m (insert ((i,true),(j,true)) {a}) = m {a} := by simp [a]
  have hb : m (insert ((i,true),(l,true)) {a}) = m {a,b} := by
    simp only [a,b]
    rw [pair_comm]
  have hsubset : ({(j,true),z,(l,true)} : Finset (P I)) ⊆ univ := subset_univ _
  have hsum := sum_le_sum_of_subset_of_nonneg hsubset
    (fun w _ _ => hnonneg w)
  have hleft : ∑ w ∈ ({(j,true),z,(l,true)} : Finset (P I)),
      m (insert ((i,true),w) {a}) = m {a} + m (insert ((i,true),z) {a}) + m {a,b} := by
    rw [sum_insert (by simp [z,hjl]),sum_insert (by simp [z,hil]),sum_singleton,
      ha,hb]
    ring
  rw [hleft,hrow] at hsum
  change m {a,b} ≤ _
  linarith only [hsum,hmissing]

private theorem reverse_first {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 1 ≤ d) (e f : P I × P I) :
    m {e,f} = m {(e.2,e.1),f} := by
  simpa [pair_comm] using h.symm {f} (by simp; omega) e.1 e.2

private theorem reverse_second {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 1 ≤ d) (e f : P I × P I) :
    m {e,f} = m {e,(f.2,f.1)} := by
  rw [pair_comm,reverse_first h hd f e,pair_comm]

private theorem top_pair_vertical_zero {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 2 ≤ d) {i j l : I} (hjl : j ≠ l) :
    m {((i,true),(j,true)),((i,true),(l,true)),((i,true),(i,false))} = 0 := by
  let a : P I × P I := ((i,true),(j,true))
  let b : P I × P I := ((i,true),(l,true))
  let z : P I × P I := ((i,true),(i,false))
  let U : Finset (P I × P I) := {a,z}
  have hUcard : U.card ≤ 2 := by
    exact (card_insert_le a {z}).trans (by simp)
  have hrow := h.row_sum U (hUcard.trans (by omega)) (i,true)
  have hnonneg (w : P I) : 0 ≤ m (insert ((i,true),w) U) := by
    have hwcard := card_insert_le ((i,true),w) U
    apply psd_nonneg h.psd
    omega
  have ha : m (insert ((i,true),(j,true)) U) = m U := by simp [a,U]
  have hz : m (insert ((i,true),(i,false)) U) = m U := by simp [z,U]
  have hb : m (insert ((i,true),(l,true)) U) = m {a,b,z} := by
    simp only [a,b,z,U]
    congr 1
    ext e
    simp only [mem_insert,mem_singleton]
    tauto
  have hsubset : ({(j,true),(i,false),(l,true)} : Finset (P I)) ⊆ univ := subset_univ _
  have hsum := sum_le_sum_of_subset_of_nonneg hsubset (fun w _ _ => hnonneg w)
  have hleft : ∑ w ∈ ({(j,true),(i,false),(l,true)} : Finset (P I)),
      m (insert ((i,true),w) U) = m U + m U + m {a,b,z} := by
    rw [sum_insert (by simp [hjl]),sum_insert (by simp),sum_singleton,ha,hz,hb]
    ring
  rw [hleft,hrow] at hsum
  have htriple : 0 ≤ m {a,b,z} := by
    apply psd_nonneg h.psd
    have haCard := card_insert_le a {b,z}
    have hbCard := card_insert_le b {z}
    have hzCard : ({z} : Finset (P I × P I)).card = 1 := card_singleton z
    omega
  linarith

private theorem reverse_first_three {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 2 ≤ d) (e f z : P I × P I) :
    m {e,f,z} = m {(e.2,e.1),f,z} := by
  have hcard : ({f,z} : Finset (P I × P I)).card ≤ 2 :=
    (card_insert_le f {z}).trans (by simp)
  simpa only using h.symm {f,z} (hcard.trans (by omega)) e.1 e.2

private theorem reverse_second_three {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 2 ≤ d) (e f z : P I × P I) :
    m {e,f,z} = m {e,(f.2,f.1),z} := by
  simpa [insert_comm] using reverse_first_three h hd f e z

/-- The vertical defect bounds the joint moment of two top edges with a shared endpoint. -/
theorem conflicting_moment_le {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 1 ≤ d)
    {e f : P I × P I} (he : e ∈ topEdges (I := I))
    (hf : f ∈ topEdges (I := I)) (hne : e ≠ f) (hc : Conflicting e f) :
    m {e,f} ≤ vertGapSum (baseProj m) := by
  obtain ⟨he₁,he₂,helt⟩ := mem_topEdges he
  obtain ⟨hf₁,hf₂,hflt⟩ := mem_topEdges hf
  rcases e with ⟨⟨ei,eb⟩,⟨ej,ec⟩⟩
  rcases f with ⟨⟨fi,fb⟩,⟨fj,fc⟩⟩
  simp only at he₁ he₂ hf₁ hf₂ helt hflt hc hne ⊢
  subst eb
  subst ec
  subst fb
  subst fc
  rcases hc with hc₁ | hc₂ | hc₃ | hc₄
  · have hif : ei = fi := congrArg Prod.fst hc₁
    subst fi
    have hj : ej ≠ fj := by
      intro heq
      subst fj
      exact hne rfl
    exact top_pair_le h hd hflt.ne hj
  · have hif : ei = fj := congrArg Prod.fst hc₂
    subst fj
    rw [reverse_second h hd]
    exact top_pair_le h hd hflt.ne' (hflt.trans helt).ne'
  · have hif : ej = fi := congrArg Prod.fst hc₃
    subst fi
    rw [reverse_first h hd]
    exact top_pair_le h hd hflt.ne (helt.trans hflt).ne
  · have hif : ej = fj := congrArg Prod.fst hc₄
    subst fj
    have hi : ei ≠ fi := by
      intro heq
      subst fi
      exact hne rfl
    rw [reverse_first h hd,reverse_second h hd]
    exact top_pair_le h hd hflt.ne' hi

/-- A conflicting top-edge pair has zero joint moment with one vertical edge. -/
theorem conflicting_with_vertical_zero {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 2 ≤ d) {e f : P I × P I}
    (he : e ∈ topEdges (I := I)) (hf : f ∈ topEdges (I := I))
    (hne : e ≠ f) (hc : Conflicting e f) :
    ∃ i : I, m {e,f,((i,true),(i,false))} = 0 := by
  obtain ⟨he₁,he₂,helt⟩ := mem_topEdges he
  obtain ⟨hf₁,hf₂,hflt⟩ := mem_topEdges hf
  rcases e with ⟨⟨ei,eb⟩,⟨ej,ec⟩⟩
  rcases f with ⟨⟨fi,fb⟩,⟨fj,fc⟩⟩
  simp only at he₁ he₂ hf₁ hf₂ helt hflt hc hne ⊢
  subst eb
  subst ec
  subst fb
  subst fc
  rcases hc with hc₁ | hc₂ | hc₃ | hc₄
  · have hif : ei = fi := congrArg Prod.fst hc₁
    subst fi
    have hj : ej ≠ fj := by
      intro heq
      subst fj
      exact hne rfl
    exact ⟨ei,top_pair_vertical_zero h hd hj⟩
  · have hif : ei = fj := congrArg Prod.fst hc₂
    subst fj
    refine ⟨ei,?_⟩
    rw [reverse_second_three h hd]
    exact top_pair_vertical_zero h hd (hflt.trans helt).ne'
  · have hif : ej = fi := congrArg Prod.fst hc₃
    subst fi
    refine ⟨ej,?_⟩
    rw [reverse_first_three h hd]
    exact top_pair_vertical_zero h hd (helt.trans hflt).ne
  · have hif : ej = fj := congrArg Prod.fst hc₄
    subst fj
    have hi : ei ≠ fi := by
      intro heq
      subst fi
      exact hne rfl
    refine ⟨ej,?_⟩
    rw [reverse_first_three h hd,reverse_second_three h hd]
    exact top_pair_vertical_zero h hd hi

/-- A large set of top-layer edges contains a zero pair moment. -/
theorem exists_pair_moment_zero {d k : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 1 ≤ d)
    (hcard : Fintype.card I = 2 * k + 1)
    (hvert : ∀ i : I, m {((i,true),(i,false))} = 1)
    {B : Finset (P I × P I)} (hB : B ⊆ topEdges (I := I))
    (hBcard : B.card = k + 1) :
    ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ m {e,f} = 0 := by
  obtain ⟨e,he,f,hf,hne,hc⟩ := exists_conflicting hcard hB hBcard
  refine ⟨e,he,f,hf,hne,le_antisymm ?_ ?_⟩
  · simpa [vertGapSum,baseProj,hvert] using
      conflicting_moment_le h hd (hB he) (hB hf) hne hc
  · exact psd_nonneg h.psd (by rw [card_pair hne]; omega)

/-- Each large top-edge set has zero moment at the available square degree. -/
theorem large_top_moment_zero {d k : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 1 ≤ d)
    (hcard : Fintype.card I = 2 * k + 1)
    (hbudget : k + 1 ≤ 2 * (d + 1))
    (hvert : ∀ i : I, m {((i,true),(i,false))} = 1)
    {B : Finset (P I × P I)} (hB : B ⊆ topEdges (I := I))
    (hBcard : B.card = k + 1) : m B = 0 := by
  obtain ⟨e,he,f,hf,hne,hzero⟩ := exists_pair_moment_zero h hd hcard hvert hB hBcard
  apply h.psd.zero_superset (A := {e,f})
  · exact (card_insert_le e {f}).trans (by simp; omega)
  · exact hzero
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact he
    · exact hf
  · rw [hBcard]
    exact hbudget

/-- The top-edge sum and the diagonal sum equal the columns plus the vertical gaps. -/
theorem two_top_sum_add_diagSum_general {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) :
    2 * ∑ e ∈ topEdges (I := I), m {e} + diagSum (baseProj m) =
      (Fintype.card I : ℝ) + vertGapSum (baseProj m) := by
  let x : I → I → ℝ := fun i j => m {((i,true),(j,true))}
  have hx : feasible 1 (baseProj m) := by
    simpa [eval,baseProj,h.norm] using feasible_eval h ∅ [] (by simp)
  have hrow (i : I) :
      (∑ j ∈ univ.erase i, x i j) +
        ∑ j ∈ univ.erase i, baseProj m (i,true) (j,false) =
          1 + (1 - baseProj m (i,true) (i,false)) := by
    have hr := hx.row_sum (i,true)
    rw [Fintype.sum_prod_type_right,Fintype.sum_bool] at hr
    have ht := add_sum_erase univ (fun j => baseProj m (i,true) (j,true)) (mem_univ i)
    have hb := add_sum_erase univ (fun j => baseProj m (i,true) (j,false)) (mem_univ i)
    rw [← ht,← hb] at hr
    simp only at hr
    rw [hx.diag] at hr
    change
      (∑ j ∈ univ.erase i, baseProj m (i,true) (j,true)) +
        ∑ j ∈ univ.erase i, baseProj m (i,true) (j,false) =
          1 + (1 - baseProj m (i,true) (i,false))
    norm_num at hr
    linarith
  have htotal :
      (∑ i : I, ∑ j ∈ univ.erase i, x i j) + diagSum (baseProj m) =
        (Fintype.card I : ℝ) + vertGapSum (baseProj m) := by
    rw [diagSum,← sum_add_distrib]
    calc
      ∑ i : I, ((∑ j ∈ univ.erase i, x i j) +
          ∑ j ∈ univ.erase i, baseProj m (i,true) (j,false))
          = ∑ i : I, (1 + (1 - baseProj m (i,true) (i,false))) :=
              sum_congr rfl fun i _ => hrow i
      _ = (Fintype.card I : ℝ) + vertGapSum (baseProj m) := by
          rw [sum_add_distrib]
          simp [vertGapSum]
  let upper := ∑ i : I, ∑ j ∈ univ.filter (fun j => i < j), x i j
  let lower := ∑ i : I, ∑ j ∈ univ.filter (fun j => j < i), x i j
  have hoff : (∑ i : I, ∑ j ∈ univ.erase i, x i j) = upper + lower := by
    dsimp only [upper,lower]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have heq : univ.erase i =
        univ.filter (fun j => i < j) ∪ univ.filter (fun j => j < i) := by
      ext j
      simp only [mem_erase,mem_univ,true_and,and_true,mem_union,mem_filter]
      constructor
      · intro hne
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · exact Or.inr hlt
        · exact Or.inl hgt
      · rintro (hlt|hgt)
        · exact hlt.ne'
        · exact hgt.ne
    rw [heq,sum_union]
    rw [disjoint_left]
    intro j hj₁ hj₂
    simp only [mem_filter,mem_univ,true_and] at hj₁ hj₂
    exact (lt_irrefl i) (hj₁.trans hj₂)
  have hlower : lower = upper := by
    simp only [lower,upper,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij,if_true,x]
      exact hx.symm (j,true) (i,true)
    · simp only [hij,if_false]
  have htop : ∑ e ∈ topEdges (I := I), m {e} = upper := by
    rw [topEdges,sum_image]
    · simp only [sum_filter,Fintype.sum_prod_type,upper,x]
    · intro a _ b _ hab
      apply Prod.ext
      · exact congrArg (fun e => e.1.1) hab
      · exact congrArg (fun e => e.2.1) hab
  rw [hoff,hlower,← two_mul,← htop] at htotal
  exact htotal

/-- Tight vertical edges remove the vertical-gap term from the count. -/
theorem two_top_sum_add_diagSum {d : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m)
    (hvert : ∀ i : I, m {((i,true),(i,false))} = 1) :
    2 * ∑ e ∈ topEdges (I := I), m {e} + diagSum (baseProj m) =
      Fintype.card I := by
  have hmain := two_top_sum_add_diagSum_general h
  simpa [vertGapSum,baseProj,hvert] using hmain

#print axioms exists_conflicting
#print axioms conflicting_moment_le
#print axioms conflicting_with_vertical_zero
#print axioms exists_pair_moment_zero
#print axioms large_top_moment_zero
#print axioms two_top_sum_add_diagSum_general
#print axioms two_top_sum_add_diagSum

end PrismMatching
