import TurnSupermodular
import TurnOverlap
import TurnRewire
import PairingStart
import LeastDefect
import PairedCompact

/-!
# A bound on the loss from each side of each cut

Minimize the largest internal defect. Then minimize the number of sets
at this maximum. If the maximum is positive,
use a smallest set at this value. A local change decreases its defect.
Supermodularity excludes a strict increase at a different maximum.
-/

namespace FractionalCuts
open Finset Filter Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {T U : V → V → V → ℝ}

private def blend (T U : V → V → V → ℝ) (t : ℝ) (v a b : V) : ℝ :=
  (1-t)*T v a b + t*U v a b

private theorem blend_paired (h : Paired x T) (k : Paired x U)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) : Paired x (blend T U t) := by
  have he (v a : V) : used (blend T U t) v a = x v a := by
    simp only [used,blend,sum_add_distrib,← mul_sum]
    rw [← used,← used,h.2,k.2]
    ring
  refine ⟨⟨?_,?_,?_,?_,?_⟩,he⟩
  · exact fun v a b => add_nonneg (mul_nonneg (by linarith) (h.1.nonneg v a b))
      (mul_nonneg ht.le (k.1.nonneg v a b))
  · intro v a b
    rw [blend,blend,h.1.symm v a b,k.1.symm v a b]
  · intro v a
    simp [blend,h.1.diag,k.1.diag]
  · intro v a
    simp [he]
  · intro S hS
    simp [ProtectedCut] at hS

omit [Fintype V] [DecidableEq V] in
private theorem blend_defect (t : ℝ) (S : Finset V) :
    defect (blend T U t) S = (1-t) * defect T S + t * defect U S := by
  simp only [defect,tripleMass,blend,sum_add_distrib,← mul_sum]
  ring

private theorem fewer_maxima (h : Paired x T) (k : Paired x U) (r : ℝ)
    (hmax : ∀ D ∈ sides V, defect T D ≤ r)
    (hsafe : ∀ D ∈ sides V, r ≤ defect T D → defect U D ≤ r)
    (S : Finset V) (hS : S ∈ sides V) (hr : r ≤ defect T S) (hlt : defect U S < r) :
    ∃ W, Paired x W ∧ (∀ D ∈ sides V, defect W D ≤ r) ∧
      ((sides V).filter (fun D => r ≤ defect W D)).card <
        ((sides V).filter (fun D => r ≤ defect T D)).card := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ D : Finset V, defect T D < r →
      defect (blend T U t) D < r := by
    rw [Filter.eventually_all]
    intro D
    by_cases hd : defect T D < r
    · have hc : ContinuousAt (fun t : ℝ => (1-t)*defect T D+t*defect U D) 0 := by fun_prop
      have hp : ∀ᶠ t : ℝ in 𝓝 0, (1-t)*defect T D+t*defect U D < r :=
        hc.eventually (eventually_lt_nhds (by simpa using hd))
      exact hp.mono fun t ht _ => by rw [blend_defect]; exact ht
    exact Eventually.of_forall fun _ ha => (hd ha).elim
  obtain ⟨t,ht,ht',hp⟩ := (show ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ t < 1 ∧ ∀ D, defect T D < r → defect (blend T U t) D < r from by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds] with t ha hb hc
    exact ⟨ha,hb,hc⟩).exists
  refine ⟨_,blend_paired h k ht ht',?_,card_lt_card ?_⟩
  · intro D hD
    rcases lt_or_ge (defect T D) r with hd|hd
    · exact (hp D hd).le
    rw [blend_defect,le_antisymm (hmax D hD) hd]
    linarith [mul_le_mul_of_nonneg_left (hsafe D hD hd) ht.le]
  · refine ⟨fun D hd => ?_,fun hsub => ?_⟩
    · obtain ⟨hD,hp'⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hD,le_of_not_gt fun hlt' => not_lt_of_ge hp' (hp D hlt')⟩
    · have hu := (mem_filter.mp (hsub (mem_filter.mpr ⟨hS,hr⟩))).2
      rw [blend_defect,le_antisymm (hmax S hS) hr] at hu
      linarith [mul_lt_mul_of_pos_left hlt ht]

/-- No proper set contains more triple mass than a path on that set. -/
theorem balanced_pairs (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ T, Paired x T ∧ ∀ S ∈ sides V, defect T S ≤ 0 := by
  obtain ⟨T,r,h,hmax,hm,hcount⟩ := least_defect (paired_compact hx) (paired_exists hx hn)
    (sides_nonempty hn)
  suffices r ≤ 0 from ⟨T,h,fun S hS => (hmax S hS).trans this⟩
  by_contra! hr
  let M := (sides V).filter fun S => r ≤ defect T S
  have hne : M.Nonempty := by
    obtain ⟨S,hS,hs⟩ := hm T h
    exact ⟨S,mem_filter.mpr ⟨hS,hs⟩⟩
  obtain ⟨S,hS,hsmall⟩ := exists_min_image M card hne
  obtain ⟨hs,he⟩ := mem_filter.mp hS
  obtain ⟨v,hv,a,ha,b,hb,c,hc,d,hd,hab,hcd⟩ := exists_overlap hx h S hs (hr.trans_le he)
  obtain ⟨U,k,hlt,hcross⟩ := exists_rewire hx h S v a b c d hv ha hb hc hd hab hcd
  have hsafe (D : Finset V) (hd' : D ∈ sides V) (hD : r ≤ defect T D) : defect U D ≤ r := by
    by_contra! hgt
    obtain ⟨hsize,hne',hu⟩ := hcross D ((hmax D hd').trans_lt hgt)
    have huni : D ∪ S ∈ sides V := by
      have hs2 := (mem_filter.mp hs).2.1
      exact mem_filter.mpr ⟨mem_univ _,hs2.trans (card_le_card subset_union_right),hu⟩
    have hinter : D ∩ S ∈ sides V := by
      have hproper := (mem_filter.mp hs).2.2
      exact mem_filter.mpr ⟨mem_univ _,hsize,fun hfull => hproper
        (eq_univ_of_forall fun u => (mem_inter.mp (hfull.symm ▸ mem_univ u :
          u ∈ D ∩ S)).2)⟩
    have hh : r ≤ defect T (D ∩ S) := by
      linarith [defect_supermodular h D S,hmax _ huni]
    have hsub : D ∩ S ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,hne'⟩
    exact not_lt_of_ge (hsmall _ (mem_filter.mpr ⟨hinter,hh⟩)) (card_lt_card hsub)
  obtain ⟨W,hw,hbound,hf⟩ := fewer_maxima h k r hmax hsafe S hs he (hlt.trans_le (hmax S hs))
  exact not_lt_of_ge (hcount W hw hbound) hf

/-- Sparse internal triples limit the loss on each side of each cut. -/
theorem Paired.loss_bounds (h : Paired x T) (hx : SubtourFeasible x)
    (hd : ∀ S ∈ sides V, defect T S ≤ 0) :
    FullTurns x T ∧ ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
      oneLoss T S ≤ 2 * (cutWeight x S - 2) := by
  have hl (S : Finset V) (hs : 2 ≤ S.card) (hp : S ≠ univ) :
      oneLoss T S ≤ 2 * (cutWeight x S - 2) := by
    rw [one_loss_eq hx h]
    exact add_le_of_nonpos_left (hd _ (mem_filter.mpr ⟨mem_univ _,hs,hp⟩))
  refine ⟨⟨h.1.nonneg,h.1.symm,h.1.diag,h.2,?_⟩,hl⟩
  intro S ha hb
  have hi := hl S ha (fun he => by simp [he] at hb)
  have ho := hl Sᶜ hb (fun he => by
    have : S = ∅ := by simpa using congrArg (fun A : Finset V => Aᶜ) he
    simp [this] at ha)
  rw [cutWeight_compl hx.symm] at ho
  rw [two_sides]
  linarith

/-- One pairing limits the loss on each side of each cut. -/
theorem balanced_turns (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ T, FullTurns x T ∧ ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
      oneLoss T S ≤ 2 * (cutWeight x S - 2) := by
  obtain ⟨T,h,hd⟩ := balanced_pairs hx hn
  exact ⟨T,h.loss_bounds hx hd⟩

#print axioms balanced_pairs
#print axioms balanced_turns
end
end FractionalCuts
