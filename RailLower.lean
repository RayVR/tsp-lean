import ValidPaths
import EndCycle

/-!
# A lower bound for three rails

Singleton blocks at equally spaced heights give a positive metric. The path
inequality gives the tour lower bound.
-/

namespace RailMixture

open Finset FractionalCuts CutObjectives TSPRealTours
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The number of consecutive edges on each rail. -/
def p (L : Fin 3 → List V) (i : Fin 3) : ℕ := (L i).length - 1

private abbrev RailCity (L : Fin 3 → List V) := Σ i : Fin 3, Fin (L i).length

private def vertex (L : Fin 3 → List V) (u : RailCity L) : V := (L u.1).get u.2

omit [Fintype V] [DecidableEq V] in
private theorem rail_nodup {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (i : Fin 3) : (L i).Nodup := by
  fin_cases i <;> simp only [List.nodup_append] at hall ⊢ <;> tauto

omit [Fintype V] [DecidableEq V] in
private theorem rails_disjoint {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) {i j : Fin 3} (hij : i ≠ j)
    {v : V} (hi : v ∈ L i) : v ∉ L j := by
  simp only [List.nodup_append] at hall
  fin_cases i <;> fin_cases j <;> simp_all [List.Disjoint] <;> aesop

omit [Fintype V] [DecidableEq V] in
private theorem vertex_injective {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) : Function.Injective (vertex L) := by
  intro u v huv
  change (L u.1).get u.2 = (L v.1).get v.2 at huv
  have hrail : u.1 = v.1 := by
    by_contra hne
    apply rails_disjoint hall hne (List.get_mem _ _)
    rw [huv]
    exact List.get_mem _ _
  rcases u with ⟨ui, up⟩
  rcases v with ⟨vi, vp⟩
  dsimp only at hrail huv ⊢
  subst vi
  have hp : up = vp := (rail_nodup hall ui).get_inj_iff.mp huv
  subst vp
  rfl

omit [Fintype V] in
private theorem vertex_surjective {L : Fin 3 → List V}
    (hcover : ∀ v, v ∈ L 0 ++ L 1 ++ L 2) : Function.Surjective (vertex L) := by
  intro v
  have build (i : Fin 3) (hi : v ∈ L i) : ∃ u : RailCity L, vertex L u = v := by
    let j := Classical.choose (List.mem_iff_get.mp hi)
    exact ⟨⟨i, j⟩, Classical.choose_spec (List.mem_iff_get.mp hi)⟩
  by_cases h0 : v ∈ L 0
  · exact build 0 h0
  by_cases h1 : v ∈ L 1
  · exact build 1 h1
  apply build 2
  simpa [h0, h1] using hcover v

private def railEquiv (L : Fin 3 → List V) (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v, v ∈ L 0 ++ L 1 ++ L 2) : RailCity L ≃ V :=
  Equiv.ofBijective (vertex L) ⟨vertex_injective hall, vertex_surjective hcover⟩

private def blocks (L : Fin 3 → List V) (i : Fin 3) :
    Finset (Finset (RailCity L)) := univ.image fun j : Fin (L i).length => {⟨i, j⟩}

private def height (L : Fin 3 → List V) (u : RailCity L) : ℝ :=
  u.2.val / (p L u.1 : ℝ)

omit [Fintype V] [DecidableEq V] in
private theorem covered_blocks (L : Fin 3 → List V) (i : Fin 3) :
    covered (blocks L i) = univ.filter fun u : RailCity L => u.1 = i := by
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    obtain ⟨A, hA, huA⟩ := mem_biUnion.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hA
    exact congrArg Sigma.fst (mem_singleton.mp huA)
  · intro hui
    rcases u with ⟨u, k⟩
    dsimp only at hui ⊢
    subst u
    apply mem_biUnion.mpr
    refine ⟨{⟨i, k⟩}, mem_image.mpr ⟨k, mem_univ _, rfl⟩, mem_singleton_self _⟩

omit [Fintype V] [DecidableEq V] in
private theorem blocks_separated (L : Fin 3 → List V) (i : Fin 3) :
    Separated (blocks L i) := by
  intro A hA D hD hAD
  obtain ⟨a, _, rfl⟩ := mem_image.mp hA
  obtain ⟨d, _, rfl⟩ := mem_image.mp hD
  have had : (⟨i, a⟩ : RailCity L) ≠ ⟨i, d⟩ := by
    intro h
    exact hAD (by simpa using h)
  simpa [Finset.disjoint_left] using had

omit [Fintype V] [DecidableEq V] in
private theorem blocks_nonempty (L : Fin 3 → List V) (i : Fin 3) :
    ∀ A ∈ blocks L i, A.Nonempty := by
  intro A hA
  obtain ⟨j, _, rfl⟩ := mem_image.mp hA
  exact singleton_nonempty _

omit [Fintype V] [DecidableEq V] in
private theorem blocks_levels (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (i : Fin 3) :
    ∃ e : Fin (p L i + 1) ≃ ↥(blocks L i),
      ∀ j, ∀ a ∈ (e j).val, height L a = (j.val : ℝ) / p L i := by
  have hLi := hL i
  have hlen : p L i + 1 = (L i).length := by unfold p; omega
  let f : Fin (L i).length → ↥(blocks L i) := fun j =>
    ⟨{⟨i, j⟩}, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h : (⟨i, a⟩ : RailCity L) = ⟨i, b⟩ :=
      Finset.singleton_injective (congrArg Subtype.val hab)
    exact Fin.ext (congrArg (fun u : RailCity L => u.2.val) h)
  have hsurj : Function.Surjective f := by
    intro A
    obtain ⟨j, _, hj⟩ := mem_image.mp A.property
    exact ⟨j, Subtype.ext hj⟩
  let e0 := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let e : Fin (p L i + 1) ≃ ↥(blocks L i) := (finCongr hlen).trans e0
  refine ⟨e, ?_⟩
  intro j a ha
  have ha' : a = (⟨i, finCongr hlen j⟩ : RailCity L) := by
    exact mem_singleton.mp (show a ∈ ({⟨i, finCongr hlen j⟩} : Finset (RailCity L)) from ha)
  subst a
  simp [height]

omit [Fintype V] [DecidableEq V] in
private theorem configuration (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length) :
    PathConfiguration (blocks L) (p L) (height L) := by
  refine
    { positive := fun i => by have hi := hL i; unfold p; omega
      pieces := blocks_separated L
      nonempty := blocks_nonempty L
      columns := ?_
      levels := blocks_levels L hL
      ends := ?_ }
  · intro i j hij
    rw [covered_blocks, covered_blocks, disjoint_left]
    intro u hui huj
    exact hij ((mem_filter.mp hui).2.symm.trans (mem_filter.mp huj).2)
  · intro u hout
    exact (hout u.1 (by rw [covered_blocks]; simp)).elim

private def sourceCost (L : Fin 3 → List V) (u v : RailCity L) : ℝ :=
  |height L u - height L v| +
    if u.1 = v.1 then 0 else 1 / (p L u.1 : ℝ) + 1 / (p L v.1 : ℝ)

omit [Fintype V] [DecidableEq V] in
private theorem sourceCost_eq (L : Fin 3 → List V) :
    sourceCost L = pathPrice (blocks L) (fun i => 1 / (p L i : ℝ)) (height L) := by
  funext u v
  unfold sourceCost pathPrice
  simp only [covered_blocks, mem_filter, mem_univ, true_and, delta]
  rcases u with ⟨i, u⟩
  rcases v with ⟨j, v⟩
  dsimp only
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> ring

omit [Fintype V] [DecidableEq V] in
private theorem source_metric (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length) :
    (∀ a, sourceCost L a a = 0) ∧
    (∀ a b, a ≠ b → 0 < sourceCost L a b) ∧
    (∀ a b, sourceCost L a b = sourceCost L b a) ∧
    ∀ a b d, sourceCost L a d ≤ sourceCost L a b + sourceCost L b d := by
  have hp (i : Fin 3) : 0 < (p L i : ℝ) := by
    have hi := hL i
    have hn : 0 < p L i := by unfold p; omega
    exact_mod_cast hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    simp [sourceCost]
  · intro a b hab
    unfold sourceCost
    by_cases hrail : a.1 = b.1
    · rw [if_pos hrail, add_zero]
      apply abs_pos.mpr
      intro heq
      have hpos : (a.2.val : ℝ) = b.2.val := by
        simp only [height, hrail] at heq
        have : (a.2.val : ℝ) / p L b.1 = b.2.val / p L b.1 := by linarith
        exact (div_left_inj' (ne_of_gt (hp b.1))).mp this
      apply hab
      rcases a with ⟨ai, ap⟩
      rcases b with ⟨bi, bp⟩
      dsimp only at hrail hpos ⊢
      subst bi
      have hp' : ap = bp := by apply Fin.ext; exact_mod_cast hpos
      subst bp
      rfl
    · rw [if_neg hrail]
      have ha := hp a.1
      have hb := hp b.1
      positivity
  · intro a b
    unfold sourceCost
    rw [abs_sub_comm]
    by_cases h : a.1 = b.1
    · simp [h]
    · simp [h, Ne.symm h, add_comm]
  · intro a b d
    have habs := abs_sub_le (height L a) (height L b) (height L d)
    have hn (i : Fin 3) : 0 ≤ 1 / (p L i : ℝ) := le_of_lt (one_div_pos.mpr (hp i))
    have hna := hn a.1
    have hnb := hn b.1
    have hnd := hn d.1
    have hpa : 0 < 1 / (p L a.1 : ℝ) := one_div_pos.mpr (hp a.1)
    have hpb : 0 < 1 / (p L b.1 : ℝ) := one_div_pos.mpr (hp b.1)
    have hpd : 0 < 1 / (p L d.1 : ℝ) := one_div_pos.mpr (hp d.1)
    have hnon (u v : RailCity L) :
        0 ≤ if u.1 = v.1 then 0
          else 1 / (p L u.1 : ℝ) + 1 / (p L v.1 : ℝ) := by
      split <;> positivity
    have hbranch :
        (if a.1 = d.1 then 0 else 1 / (p L a.1 : ℝ) + 1 / (p L d.1 : ℝ)) ≤
          (if a.1 = b.1 then 0 else 1 / (p L a.1 : ℝ) + 1 / (p L b.1 : ℝ)) +
          (if b.1 = d.1 then 0 else 1 / (p L b.1 : ℝ) + 1 / (p L d.1 : ℝ)) := by
      by_cases had : a.1 = d.1
      · rw [if_pos had]
        exact add_nonneg (hnon a b) (hnon b d)
      by_cases hab : a.1 = b.1
      · have hbd : b.1 ≠ d.1 := fun h => had (hab.trans h)
        rw [if_neg had, if_pos hab, zero_add, if_neg hbd]
        simp only [hab]
        exact le_rfl
      by_cases hbd : b.1 = d.1
      · rw [if_neg had, if_neg hab, if_pos hbd, add_zero]
        simp only [hbd]
        exact le_rfl
      rw [if_neg had, if_neg hab, if_neg hbd]
      linarith
    unfold sourceCost
    linarith

omit [Fintype V] [DecidableEq V] in
private theorem isTour_comap {W : Type} (e : W ≃ V) {r : V} {l : List V}
    (h : IsTour r l) : IsTour (e.symm r) (l.map e.symm) := by
  refine ⟨h.1.map e.symm.injective, ?_, ?_⟩
  · intro hr
    obtain ⟨a, ha, har⟩ := List.mem_map.mp hr
    exact h.2.1 ((e.symm.injective har) ▸ ha)
  · intro w
    rcases h.2.2 (e w) with hw | hw
    · exact .inl (by simpa using congrArg e.symm hw)
    · exact .inr (List.mem_map.mpr ⟨e w, hw, e.symm_apply_apply w⟩)

omit [Fintype V] [DecidableEq V] in
private theorem pathCost_comap {W : Type} (e : W ≃ V) (d : W → W → ℝ)
    (r : V) (l : List V) (z : V) :
    pathCost d (e.symm r) (l.map e.symm) (e.symm z) =
      pathCost (fun a b => d (e.symm a) (e.symm b)) r l z := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, pathCost, ih]

/-- Pay one step at each vertex. -/
private def price (L : Fin 3 → List V) (u : RailCity L) : ℝ :=
  1 / (p L u.1 : ℝ)

/-- Each consecutive edge gets one refund, in the direction of its predecessor. -/
private def refund (L : Fin 3 → List V) (u v : RailCity L) : ℝ :=
  if u.1 = v.1 ∧ u.2.val = v.2.val + 1 then price L u else 0

omit [Fintype V] [DecidableEq V] in
private theorem refund_row (L : Fin 3 → List V) (i : Fin 3) (u : Fin (L i).length) :
    ∑ v, refund L ⟨i, u⟩ v =
      price L ⟨i, u⟩ - if u.val = 0 then price L ⟨i, u⟩ else 0 := by
  by_cases h : u.val = 0
  · simp [refund, h]
  let w : RailCity L := ⟨i, ⟨u.val - 1, by omega⟩⟩
  have hw (v : RailCity L) : (i = v.1 ∧ u.val = v.2.val + 1) ↔ v = w := by
    constructor
    · rcases v with ⟨j, v⟩
      dsimp only
      rintro ⟨rfl, hv⟩
      have he : v = (⟨u.val - 1, by omega⟩ : Fin (L i).length) := Fin.ext (by dsimp; omega)
      rw [he]
    · rintro rfl
      exact ⟨rfl, by dsimp [w]; omega⟩
  simp only [refund, hw, Fintype.sum_ite_eq', h, if_false, sub_zero]

omit [Fintype V] [DecidableEq V] in
private theorem price_total (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length) :
    2 * (∑ u, price L u) - (∑ u, ∑ v, refund L u v) = pathBase (p L) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma (fun u ↦ ∑ v, refund L u v), mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hi := hL i
  have hp : (0 : ℝ) < p L i := by exact_mod_cast (show 0 < p L i by unfold p; omega)
  have hlen : ((L i).length : ℝ) = (p L i : ℝ) + 1 := by
    exact_mod_cast (show (L i).length = p L i + 1 by unfold p; omega)
  let z : Fin (L i).length := ⟨0, by omega⟩
  have hz (u : Fin (L i).length) : u.val = 0 ↔ u = z := by rw [Fin.ext_iff]
  simp only [refund_row, sum_sub_distrib, hz, Fintype.sum_ite_eq', price, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, hlen]
  field_simp
  ring

private theorem ordered_price (a b : ℕ) (hab : a < b)
    (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (r + r) * z ≤ |a * r - b * r| * z +
      (if a = b + 1 then r else 0) + (if b = a + 1 then r else 0) := by
  rw [if_neg (show a ≠ b + 1 by omega), add_zero, abs_sub_comm]
  have h := le_abs_self ((b : ℝ) * r - (a : ℝ) * r)
  by_cases he : b = a + 1
  · rw [if_pos he]
    have h1 : r ≤ |(b : ℝ) * r - (a : ℝ) * r| := by
      apply le_trans _ h
      rw [he, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_right h1 hz]
  · rw [if_neg he, add_zero]
    have hk : (a : ℝ) + 2 ≤ b := by exact_mod_cast (show a + 2 ≤ b by omega)
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hk hr]) hz

omit [Fintype V] [DecidableEq V] in
private theorem price_step (L : Fin 3 → List V) (u v : RailCity L)
    (huv : u ≠ v) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (price L u + price L v) * z ≤
      sourceCost L u v * z + refund L u v + refund L v u := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  by_cases h : i = j
  · subst j
    have hab : a.val ≠ b.val := fun e ↦ huv (by rw [Fin.ext e])
    have hp : 0 ≤ 1 / (p L i : ℝ) := by positivity
    simp only [sourceCost, height, refund, price, if_pos, true_and, add_zero]
    have hmul (n : ℕ) : (n : ℝ) / p L i = n * (1 / (p L i : ℝ)) := by ring
    rw [hmul, hmul]
    rcases lt_or_gt_of_ne hab with hlt|hlt
    · exact ordered_price a b hlt _ _ hp hz hz'
    · rw [abs_sub_comm, add_right_comm]
      exact ordered_price b a hlt _ _ hp hz hz'
  · simp only [sourceCost, refund, h, Ne.symm h, false_and, if_false, add_zero, price]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hz

private theorem source_lower (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (e : RailCity L ≃ V) (hn : 3 ≤ Fintype.card V)
    (x : V → V → ℝ) (hx : SubtourFeasible x) :
    pathBase (p L) ≤ objective (fun a b ↦ sourceCost L (e.symm a) (e.symm b)) x := by
  let C := fun a b ↦ sourceCost L (e.symm a) (e.symm b)
  let P := fun a ↦ price L (e.symm a)
  let R := fun a b ↦ refund L (e.symm a) (e.symm b)
  have h (a b : V) : (P a + P b) * x a b ≤ C a b * x a b + R a b + R b a := by
    by_cases hab : a = b
    · subst b
      simp [hx.diag_zero, R, refund]
    · exact price_step L _ _ (e.symm.injective.ne hab) _ (hx.nonneg a b)
        (HalfCuts.subtour_edge_le_one hn hx hab)
  have hs := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun a _ ↦
    sum_le_sum (s := univ) fun b _ ↦ h a b) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [sum_add_distrib] at hs
  rw [sum_comm (f := fun a b ↦ R b a)] at hs
  have hp := objective_potential hx.symm hx.row_sum P
  have hprice : ∑ u, P u = ∑ u, price L u := e.symm.sum_comp (price L)
  have hrefund : ∑ u, ∑ v, R u v = ∑ u, ∑ v, refund L u v := by
    simp only [R, Equiv.sum_comp]
    exact e.symm.sum_comp (fun u ↦ ∑ v, refund L u v)
  rw [hprice] at hp
  rw [hrefund] at hs
  rw [← price_total L hL]
  change _ ≤ objective C x
  unfold objective at hp ⊢
  linarith only [hp, hs]

/-- Three disjoint rails give a positive metric with the path lower bound. -/
theorem exists_metric (L : Fin 3 → List V) (hn : 3 ≤ Fintype.card V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v, v ∈ L 0 ++ L 1 ++ L 2)
    (hL : ∀ i, 2 ≤ (L i).length) :
    ∃ c : V → V → ℝ,
      (∀ a, c a a = 0) ∧
      (∀ a b, a ≠ b → 0 < c a b) ∧
      (∀ a b, c a b = c b a) ∧
      (∀ a b d, c a d ≤ c a b + c b d) ∧
      (∀ x, SubtourFeasible x → pathBase (p L) ≤ objective c x) ∧
      (∀ {r : V} {l : List V}, IsTour r l →
        1 + pathBase (p L) ≤ pathCost c r l r) ∧
      (∀ i j (hj : j + 1 < (L i).length),
        c ((L i).get ⟨j, Nat.lt_of_succ_lt hj⟩) ((L i).get ⟨j + 1, hj⟩) =
          1 / (p L i : ℝ)) ∧
      (∀ i j, i ≠ j →
        c ((L i).get ⟨0, by have := hL i; omega⟩)
            ((L j).get ⟨0, by have := hL j; omega⟩) =
          1 / (p L i : ℝ) + 1 / (p L j : ℝ)) ∧
      ∀ i j, i ≠ j →
        c ((L i).get ⟨(L i).length - 1, by have := hL i; omega⟩)
            ((L j).get ⟨(L j).length - 1, by have := hL j; omega⟩) =
          1 / (p L i : ℝ) + 1 / (p L j : ℝ) := by
  let e := railEquiv L hall hcover
  let c : V → V → ℝ := fun a b => sourceCost L (e.symm a) (e.symm b)
  refine ⟨c, ?_, ?_, ?_, ?_, source_lower L hL e hn, ?_, ?_, ?_, ?_⟩
  · exact fun a => (source_metric L hL).1 (e.symm a)
  · intro a b hab
    exact (source_metric L hL).2.1 _ _ (fun h => hab (e.symm.injective h))
  · exact fun a b => (source_metric L hL).2.2.1 (e.symm a) (e.symm b)
  · exact fun a b d => (source_metric L hL).2.2.2 (e.symm a) (e.symm b) (e.symm d)
  · intro r l ht
    haveI : Nontrivial (RailCity L) := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_sigma]
      have h0 := hL 0
      simp only [Fintype.card_fin]
      exact lt_of_lt_of_le (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0)))
    have ht' : IsTour (e.symm r) (l.map e.symm) := isTour_comap e ht
    have hb := (configuration L hL).valid_tour (by decide) ht'
    rw [← sourceCost_eq L] at hb
    exact hb.trans_eq (pathCost_comap e (sourceCost L) r l r)
  · intro i j hj
    have hfirst : e.symm ((L i).get ⟨j, Nat.lt_of_succ_lt hj⟩) =
        (⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩ : RailCity L) := by
      apply e.injective
      simp [e, railEquiv, vertex]
    have hnext : e.symm ((L i).get ⟨j + 1, hj⟩) =
        (⟨i, ⟨j + 1, hj⟩⟩ : RailCity L) := by
      apply e.injective
      simp [e, railEquiv, vertex]
    rw [show c _ _ = sourceCost L _ _ from rfl, hfirst, hnext]
    have hp : (0 : ℝ) < (p L i : ℝ) := by
      have hi := hL i
      exact_mod_cast (show 0 < p L i by unfold p; omega)
    simp only [sourceCost, height, Sigma.fst, Sigma.snd, if_pos rfl, add_zero]
    rw [abs_of_nonpos]
    · field_simp [ne_of_gt hp]
    · exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hp))
  · intro i j hij
    have hi : e.symm ((L i).get ⟨0, by have := hL i; omega⟩) =
        (⟨i, ⟨0, by have := hL i; omega⟩⟩ : RailCity L) := by
      apply e.injective
      simp [e, railEquiv, vertex]
    have hj : e.symm ((L j).get ⟨0, by have := hL j; omega⟩) =
        (⟨j, ⟨0, by have := hL j; omega⟩⟩ : RailCity L) := by
      apply e.injective
      simp [e, railEquiv, vertex]
    rw [show c _ _ = sourceCost L _ _ from rfl, hi, hj]
    simp [sourceCost, height, hij]
  · intro i j hij
    have hi : e.symm ((L i).get ⟨(L i).length - 1, by have := hL i; omega⟩) =
        (⟨i, ⟨(L i).length - 1, by have := hL i; omega⟩⟩ : RailCity L) := by
      apply e.injective
      simp [e, railEquiv, vertex]
    have hj : e.symm ((L j).get ⟨(L j).length - 1, by have := hL j; omega⟩) =
        (⟨j, ⟨(L j).length - 1, by have := hL j; omega⟩⟩ : RailCity L) := by
      apply e.injective
      simp [e, railEquiv, vertex]
    rw [show c _ _ = sourceCost L _ _ from rfl, hi, hj]
    have hpi : (p L i : ℝ) ≠ 0 := by
      have hiL := hL i
      exact_mod_cast (show p L i ≠ 0 by unfold p; omega)
    have hpj : (p L j : ℝ) ≠ 0 := by
      have hjL := hL j
      exact_mod_cast (show p L j ≠ 0 by unfold p; omega)
    simp only [sourceCost, height, Sigma.fst, Sigma.snd, if_neg hij]
    change |(p L i : ℝ) / p L i - (p L j : ℝ) / p L j| +
      (1 / (p L i : ℝ) + 1 / (p L j : ℝ)) = _
    rw [div_self hpi, div_self hpj]
    norm_num

#print axioms RailMixture.exists_metric

end

end RailMixture
