import CleanComponents
import RootCutLevels
import ComponentBorders

/-!
# Component bound for a vertex cut

If you remove the cut of one vertex, that vertex is a component of size one.
The sum of the cut sizes of all components is not more than two times the cut size of that vertex.
Each other component with a cut of size one or more has a cut of size `2 * m` or more.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

private lemma singleton_mem_star :
    ({v} : Finset V) ∈ (clusters g (univ \ border g {v}) univ).parts := by
  refine mem_clusters.mpr ⟨singleton_nonempty v, subset_univ _, ?_, ?_⟩
  · intro x hx u hu f _
    rw [mem_singleton.mp hx, mem_singleton.mp hu]
  · rw [across_full]
    exact sdiff_disjoint

private lemma zero_border_sub :
    ((clusters g (univ \ D) univ).parts.filter fun A => (border g A).card = 0) ⊆
      (clusters g univ univ).parts := by
  intro A hA
  obtain ⟨hAp, h0⟩ := mem_filter.mp hA
  obtain ⟨hne, hsub, hJ, _⟩ := mem_clusters.mp hAp
  refine mem_clusters.mpr ⟨hne, hsub, joins_mono hJ (subset_univ _), ?_⟩
  rw [across_full, card_eq_zero.mp h0]
  exact disjoint_empty_right _

theorem star_cap {m d : ℕ} (hp : 0 < m) (hd : 0 < d)
    (hs : (border g {v}).card = 2 * d)
    (hl : ∀ A, 0 < (border g A).card → 2 * m ≤ (border g A).card) :
    (clusters g (univ \ border g {v}) univ).parts.card + m ≤
      (clusters g univ univ).parts.card + d + 1 := by
  let P := clusters g (univ \ border g {v}) univ
  let Q := clusters g univ univ
  let Z := P.parts.filter fun A => (border g A).card = 0
  have hvP : ({v} : Finset V) ∈ P.parts := singleton_mem_star
  have hvZ : ({v} : Finset V) ∉ Z := fun h => by
    have := (mem_filter.mp h).2
    omega
  have hZQ : Z ⊆ Q.parts := zero_border_sub
  have hqv : Q.part v ∉ Z := fun h => by
    obtain ⟨hP, h0⟩ := mem_filter.mp h
    have heq : Q.part v = {v} :=
      P.eq_of_mem_parts hP hvP (Q.mem_part_self.mpr (mem_univ v)) (mem_singleton_self v)
    rw [heq] at h0
    omega
  have hZcard : Z.card + 1 ≤ Q.parts.card := by
    have hins : insert (Q.part v) Z ⊆ Q.parts :=
      insert_subset (Q.part_mem.mpr (mem_univ v)) hZQ
    simpa [card_insert_of_not_mem hqv] using card_le_card hins
  let T := insert ({v} : Finset V) Z
  let R := P.parts \ T
  have hT : T ⊆ P.parts := insert_subset hvP (filter_subset _ _)
  have hPcard : P.parts.card = R.card + Z.card + 1 := by
    have h1 : R.card + T.card = P.parts.card := card_sdiff_add_card_eq_card hT
    rw [card_insert_of_not_mem hvZ] at h1
    omega
  have hsum : ∑ A ∈ P.parts, (border g A).card ≤ 4 * d := by
    have h : ∑ A ∈ P.parts, (border g A).card ≤ 2 * (border g {v}).card :=
      border_sum_le (g := g) (border g {v})
    omega
  have hRsum : ∑ A ∈ R, (border g A).card ≤ 2 * d := by
    have hsplit : (∑ A ∈ R, (border g A).card) + ∑ A ∈ T, (border g A).card =
        ∑ A ∈ P.parts, (border g A).card := sum_sdiff hT
    have hTsum : ∑ A ∈ T, (border g A).card = (border g {v}).card + ∑ A ∈ Z, (border g A).card :=
      sum_insert hvZ
    omega
  have hRlow : 2 * (m * R.card) ≤ ∑ A ∈ R, (border g A).card := by
    calc
      2 * (m * R.card) = ∑ _ ∈ R, (2 * m) := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ A ∈ R, (border g A).card := sum_le_sum fun A hA => by
        obtain ⟨hAp, hAnT⟩ := mem_sdiff.mp hA
        refine hl A (Nat.pos_of_ne_zero fun h0 => ?_)
        exact hAnT (mem_insert_of_mem (mem_filter.mpr ⟨hAp, h0⟩))
  have hmd : m ≤ d := by
    have := hl {v} (by omega)
    omega
  have hms : m * R.card ≤ d := by omega
  have hsm : R.card + m ≤ d + 1 := by
    cases hs' : R.card with
    | zero => omega
    | succ s =>
      cases hm' : m with
      | zero => omega
      | succ k =>
        rw [hs', hm'] at hms
        have : (k + 1) * (s + 1) = k * s + k + s + 1 := by ring
        omega
  change P.parts.card + m ≤ Q.parts.card + d + 1
  omega

end
end RailBridge.Uniform

/-!
# Mass off a vertex star

Compare the number of binary flows that are zero on a vertex star with the total number.
The ratio gives a maximum limit for the average of `off` at that vertex.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

theorem off_bound {m d : ℕ}
    (hs : (border g {v}).card = 2 * d)
    (hc : (clusters g (univ \ border g {v}) univ).parts.card + m ≤
      (clusters g univ univ).parts.card + d + 1) :
    2 ^ d * average g (off g v ∅) ≤ 2 * (1 / (2 : ℝ)^m) := by
  set S : Finset E := border g {v}
  have havg : average g (off g v ∅) =
      (((allCycles g).filter fun x => Disjoint (selected x) S).card : ℝ) /
        ((allCycles g).card : ℝ) := by
    simp [average, off, S, Finset.sum_boole]
  have hS := binary_count g S
  rw [← filter_disjoint_card g S] at hS
  have h0 := binary_count g ∅
  have h0card :
      (univ.filter fun x : E → ZMod 2 =>
        (∀ f : V → ZMod 2, ∑ e, x e * Binary.diff g f e = 0) ∧
          ∀ e ∈ (∅ : Finset E), x e = 0).card = (allCycles g).card := by
    simpa using (filter_disjoint_card g ∅).symm
  rw [h0card, sdiff_empty] at h0
  have hnat :
      2 ^ d * ((allCycles g).filter fun x => Disjoint (selected x) S).card * 2 ^ m ≤
        2 * (allCycles g).card := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ Fintype.card V)
    calc
      2 ^ d * ((allCycles g).filter fun x => Disjoint (selected x) S).card * 2 ^ m *
          2 ^ Fintype.card V
        = 2 ^ d * (((allCycles g).filter fun x => Disjoint (selected x) S).card *
            2 ^ Fintype.card V) * 2 ^ m := by ring
      _ = 2 ^ d * 2 ^ ((univ \ S).card + (clusters g (univ \ S) univ).parts.card) * 2 ^ m := by
            rw [hS]
      _ = 2 ^ (d + ((univ \ S).card + (clusters g (univ \ S) univ).parts.card) + m) := by
            rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (1 + ((univ : Finset E).card + (clusters g univ univ).parts.card)) := by
            apply Nat.pow_le_pow_right (by norm_num)
            have hsub : (univ \ S).card + S.card = (univ : Finset E).card :=
              Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
            omega
      _ = 2 * 2 ^ ((univ : Finset E).card + (clusters g univ univ).parts.card) := by
            rw [pow_add, pow_one]
      _ = 2 * ((allCycles g).card * 2 ^ Fintype.card V) := by rw [← h0]
      _ = 2 * (allCycles g).card * 2 ^ Fintype.card V := by ring
  have hpos : (0 : ℝ) < ((allCycles g).card : ℝ) := Nat.cast_pos.mpr (card_allCycles_pos g)
  rw [havg, ← mul_div_assoc, mul_one_div, div_le_div_iff₀ hpos (by positivity)]
  exact_mod_cast hnat

end
end RailBridge.Uniform

/-!
# A bound from the sizes of cuts to a root

Select a nonroot active vertex of minimum level.
Each pair removes two edges at the vertex.
The last pair has equal values in each flow.
Each other pair can double the probability that all marks and nonloop edges at the vertex are inactive.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

private theorem exhaust_star (hvr : v ≠ r) (hk : k v = 0)
    (d : ℕ) (hg : supports g r k) (hs : (border g {v}).card = 2 * (d + 1))
    (hd : Disjoint D (border g {v})) (hn : ∀ e ∈ D, (g e).1 ≠ v) :
    ∃ (h : E → V × V) (T : Finset E),
      supports h r k ∧ border h {v} = ∅ ∧
      (∀ u, border g {u} = ∅ → border h {u} = ∅) ∧
      (∀ e ∈ T, (h e).1 ≠ v) ∧
      average g (score g v D) ≤ average h (score h v T) ∧
      average h (off h v T) ≤ 2 ^ d * average g (off g v D) := by
  induction d using Nat.strong_induction_on generalizing g D with
  | h d ih =>
    obtain ⟨a, ha, b, hb, hab, hp⟩ := legal_pair hg hvr hk (v := v) (by omega)
    let f := reroute g v a b
    have hc : (border f {v}).card = 2 * d := by
      have hbe := mem_erase.mpr ⟨Ne.symm hab, hb⟩
      rw [reroute_star ha hb hab, card_erase_of_mem hbe, card_erase_of_mem ha]
      omega
    have hi : ∀ u, border g {u} = ∅ → border f {u} = ∅ :=
      fun _ hu => reroute_isolated ha hb hab hu
    have hm := score_gain ha hb hab hd
    obtain ⟨hd', hn'⟩ := reroute_mark ha hb hd hn
    cases d with
    | zero =>
      refine ⟨f, insert a D, hp, card_eq_zero.mp (by simpa using hc), hi, hn', hm, ?_⟩
      rw [pow_zero, one_mul, off_two ha hb hab hd (by omega)]
    | succ i =>
      obtain ⟨h, T, hh, hv, hz, ht, hs', ho⟩ :=
        ih i (Nat.lt_succ_self i) hp hc hd' hn'
      refine ⟨h, T, hh, hv, fun u hu => hz u (hi u hu), ht, hm.trans hs', ho.trans ?_⟩
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (off_gain ha hb hab hd) (by positivity)

private theorem drop_vertex (hg : supports g r k) (hvr : v ≠ r) (hs : border g {v} ≠ ∅)
    (hl : ∀ u, u ≠ r → border g {u} ≠ ∅ → k v ≤ k u) :
    ∃ h : E → V × V, supports h r (Function.update k v 0) ∧ border h {v} = ∅ ∧
      (∀ u, border g {u} = ∅ → border h {u} = ∅) ∧
      average g (fun X => ((clusters g X univ).parts.card : ℝ) - 1) + 1 ≤
        average h (fun X => ((clusters h X univ).parts.card : ℝ) - 1) + 1 / 2 ^ k v := by
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  obtain ⟨d, hd⟩ := (hg {v}).2
  obtain _ | d := d
  · omega
  have hs' : (border g {v}).card = 2 * (d+1) := by omega
  obtain ⟨h, T, hh, hv, hz, ht, ha, ho⟩ :=
    exhaust_star hvr (Function.update_self v 0 k) d (support_drop hg v) hs'
      (D := ∅) (by simp) (by simp)
  refine ⟨h, hh, hv, hz, (score_cost hv ht ha).trans (add_le_add le_rfl ?_)⟩
  by_cases hk : k v = 0
  · rw [hk, pow_zero, div_one, ← average_one h]
    exact average_mono fun X => by simp only [off]; split <;> norm_num
  have hc := star_cap (Nat.pos_of_ne_zero hk) (Nat.succ_pos d) hs' (support_lower hg hl)
  have hn := off_bound hs' hc
  rw [pow_succ] at hn
  linarith only [ho, hn]

/-- Expected component excess for an Eulerian graph with lower bounds on the
sizes of cuts from each vertex to the root. Loops and parallel edges are allowed. -/
theorem root_average (hg : supports g r k) :
    average g (fun X => ((clusters g X univ).parts.card : ℝ) - 1) ≤
      ∑ u ∈ univ.erase r, 1 / (2 : ℝ) ^ k u := by
  classical
  let active (f : E → V × V) := (univ.erase r).filter fun u => border f {u} ≠ ∅
  generalize hN : (active g).card = N
  induction N using Nat.strong_induction_on generalizing g k with
  | h N ih =>
    rcases (active g).eq_empty_or_nonempty with he | he
    · have hz : ∀ u ∈ univ.erase r, k u = 0 := by
        intro u hu
        have hu' : border g {u} = ∅ := by
          by_contra hc
          exact (nonempty_iff_ne_empty.mp ⟨u, mem_filter.mpr ⟨hu, hc⟩⟩) he
        have h := level_star hg (mem_erase.mp hu).1
        rw [hu', card_empty] at h
        omega
      rw [sum_congr (rfl : univ.erase r = univ.erase r) (fun u hu => by rw [hz u hu, pow_zero, div_one] :
        ∀ u ∈ univ.erase r, 1 / (2 : ℝ) ^ k u = 1)]
      have hcard : ((univ.erase r).card : ℝ) + 1 = ((univ : Finset V).card : ℝ) := by
        exact_mod_cast card_erase_add_one (mem_univ r)
      have hm : average g (fun X => ((clusters g X univ).parts.card : ℝ) - 1) ≤
          average g (fun _ => (univ.erase r).card) := by
        apply average_mono
        intro X
        have h : ((clusters g X univ).parts.card : ℝ) ≤ ((univ : Finset V).card : ℝ) :=
          Nat.cast_le.mpr (clusters g X univ).card_parts_le_card
        linarith only [h, hcard]
      have hpos : ((allCycles g).card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (card_allCycles_pos g))
      exact hm.trans (le_of_eq (by simp [average, mul_div_cancel_left₀ _ hpos]))
    obtain ⟨v, hv, hmin⟩ := exists_min_image (active g) k he
    obtain ⟨hve, hdeg⟩ := mem_filter.mp hv
    obtain ⟨f, hf, hz, hm, hc⟩ := drop_vertex hg (mem_erase.mp hve).1 hdeg
      (fun u hu hn => hmin u (mem_filter.mpr ⟨mem_erase.mpr ⟨hu, mem_univ _⟩, hn⟩))
    have hlt : (active f).card < N := by
      rw [← hN]
      apply card_lt_card
      refine ⟨fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,
        fun h => (mem_filter.mp hu).2 (hm u h)⟩, ?_⟩
      exact fun hs => (mem_filter.mp (hs hv)).2 hz
    have hi := ih _ hlt hf rfl
    rw [← add_sum_erase _ _ hve] at hi ⊢
    have heq := sum_congr (rfl : (univ.erase r).erase v = (univ.erase r).erase v) (fun u hu => by
      rw [Function.update_of_ne (mem_erase.mp hu).1] :
      ∀ u ∈ (univ.erase r).erase v,
        1 / (2 : ℝ) ^ Function.update k v 0 u = 1 / (2 : ℝ) ^ k u)
    rw [heq, Function.update_self, pow_zero, div_one] at hi
    linarith only [hi, hc]

end
end RailBridge.Uniform

/-!
# Even cuts of size `2m` or more
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

theorem mincut_average [Nonempty V] {m : ℕ}
    (hc : ∀ A : Finset V, A.Nonempty → A ≠ univ →
      2 * m ≤ (border g A).card ∧ Even (border g A).card) :
    excess g (cycleWeight g) univ ≤ ((Fintype.card V : ℝ) - 1) / 2 ^ m := by
  let r : V := Classical.arbitrary V
  have hs : supports g r (fun _ => m) := by
    intro A
    by_cases hz : A = ∅
    · subst A
      have he : border g ∅ = ∅ := by ext; simp
      simp [he, demand]
    by_cases ha : A = univ
    · subst A
      simp [univ_border, demand]
    obtain ⟨h, he⟩ := hc A (nonempty_iff_ne_empty.mpr hz) ha
    refine ⟨le_trans (Nat.mul_le_mul_left _ ?_) h, he⟩
    apply Finset.sup_le
    intro u _
    split <;> simp
  have hn : ((univ.erase r).card : ℝ) + 1 = (Fintype.card V : ℝ) := by
    exact_mod_cast (card_erase_add_one (mem_univ r)).trans card_univ
  rw [cycle_average]
  refine (root_average hs).trans ?_
  rw [sum_const, nsmul_eq_mul, ← hn, add_sub_cancel_right, ← mul_div_assoc, mul_one]

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.root_average
#print axioms RailBridge.Uniform.mincut_average
