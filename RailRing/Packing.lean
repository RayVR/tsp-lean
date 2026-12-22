import RailRing.Flow
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Maximum packing of single laps

The coefficients can be real or integral. Each positive residual arc and each positive
coefficient lie in the same closed additive subgroup. This permits a transfer between laps.
-/

namespace RailRing
open Finset
noncomputable section

variable {n : ℕ} [NeZero n]

abbrev Weights (n : ℕ) := Word n → ℝ

def load (p : Weights n) : Flow n :=
  fun i a b => ∑ u, p u * lap u i a b

def rest (w : Flow n) (p : Weights n) : Flow n := w - load p

structure Packing (A : AddSubgroup ℝ) (w : Flow n) (p : Weights n) : Prop where
  nonneg : ∀ u, 0 ≤ p u
  coeff : ∀ u, p u ∈ A
  available : ∀ i a b, 0 ≤ rest w p i a b

structure Maximum (A : AddSubgroup ℝ) (w : Flow n) (p : Weights n) : Prop
    extends Packing A w p where
  bound : ∀ q, Packing A w q → ∑ u, q u ≤ ∑ u, p u

variable {w : Flow n} {m : ℝ} {A : AddSubgroup ℝ} {p : Weights n}

theorem Packing.balanced (hp : Packing A w p) (hw : Balanced w m) :
    Balanced (rest w p) (m - ∑ u, p u) where
  nonneg := hp.available
  slot := by
    intro i
    simp only [rest, Pi.sub_apply, sum_sub_distrib, hw.slot, sub_right_inj]
    unfold load
    simp_rw [sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Word n)))]
    simp only [← mul_sum, (lap_balanced _).slot, mul_one]
  state := by
    intro i b
    simp only [rest, Pi.sub_apply, sum_sub_distrib, hw.state, sub_right_inj, load]
    rw [sum_comm, sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Word n)))]
    simp only [← mul_sum, (lap_balanced _).state]

theorem Packing.rest_mem (hp : Packing A w p) (hw : ∀ i a b, w i a b ∈ A)
    (i : Fin n) (a b : Bool) : rest w p i a b ∈ A := by
  refine A.sub_mem (hw i a b) (A.sum_mem fun u _ => ?_)
  simp only [lap, mul_ite, mul_one, mul_zero]
  split
  · exact hp.coeff u
  · exact A.zero_mem

theorem Packing.mass_le (hp : Packing A w p) (hw : Balanced w m) :
    (∑ u, p u) ≤ m := by
  apply sub_nonneg.mp
  rw [← (hp.balanced hw).slot 0]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => hp.available _ a b

/-- The maximum exists for real coefficients and for each integer grid. -/
theorem maximum_exists (hw : Balanced w m) (hA : IsClosed (A : Set ℝ)) :
    ∃ p, Maximum A w p := by
  let K : Set (Weights n) := {p | Packing A w p}
  have hact (i : Fin n) (a b : Bool) :
      Continuous (fun p : Weights n => rest w p i a b) :=
    continuous_const.sub <| continuous_finset_sum _ fun u _ =>
      (continuous_apply u).mul continuous_const
  have he : K = (⋂ u, {p : Weights n | 0 ≤ p u}) ∩
      ((⋂ u, {p : Weights n | p u ∈ A}) ∩
       (⋂ i, ⋂ a, ⋂ b, {p : Weights n | 0 ≤ rest w p i a b})) := by
    ext p
    simp only [K, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.nonneg,h.coeff,h.available⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  have hc : IsClosed K := by
    rw [he]
    exact (isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)).inter
      ((isClosed_iInter fun u => hA.preimage (continuous_apply u)).inter
      (isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_le continuous_const (hact i a b)))
  have hk : K ⊆ Set.Icc (0 : Weights n) (fun _ => m) := by
    intro p hp
    change Packing A w p at hp
    exact ⟨hp.nonneg, fun u => (single_le_sum (fun v _ => hp.nonneg v)
      (mem_univ u)).trans (hp.mass_le hw)⟩
  have hcomp := isCompact_Icc.of_isClosed_subset hc hk
  have hne : K.Nonempty := by
    refine ⟨0, fun _ => le_rfl, fun _ => A.zero_mem, fun i a b => ?_⟩
    simpa [rest, load] using hw.nonneg i a b
  have hcont : Continuous (fun p : Weights n => ∑ u, p u) :=
    continuous_finset_sum _ fun u _ => continuous_apply u
  obtain ⟨p,hp,hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  exact ⟨p,hp,fun q hq => hmax hq⟩

private def change (p : Weights n) (u : Word n) (t : ℝ) : Weights n :=
  fun v => p v + if v = u then t else 0

omit [NeZero n] in
private theorem sum_change (u : Word n) (t : ℝ) :
    (∑ v, change p u t v) = ∑ v, p v + t := by
  simp [change, sum_add_distrib]

private theorem rest_change (u : Word n) (t : ℝ) (i : Fin n) (a b : Bool) :
    rest w (change p u t) i a b = rest w p i a b - t * lap u i a b := by
  simp [change, rest, load, add_mul, ite_mul, sum_add_distrib, sub_add_eq_sub_sub]

private theorem grow {u : Word n} {t : ℝ} (hp : Packing A w p)
    (ht : t ∈ A) (hn : 0 ≤ p u + t)
    (h : ∀ i, t ≤ rest w p i (u i) (u (i+1))) :
    Packing A w (change p u t) where
  nonneg := by
    intro v
    by_cases he : v = u
    · subst v
      simpa [change] using hn
    · simpa [change, he] using hp.nonneg v
  coeff := by
    intro v
    apply A.add_mem (hp.coeff v)
    split
    · exact ht
    · exact A.zero_mem
  available := by
    intro i a b
    rw [rest_change]
    unfold lap
    split
    next he =>
      obtain ⟨rfl,rfl⟩ := he
      rw [mul_one]
      exact sub_nonneg.mpr (h i)
    next => simpa using hp.available i a b

theorem Maximum.closed (hp : Maximum A w p) (hw : ∀ i a b, w i a b ∈ A) :
    Closed (rest w p) := by
  intro u h
  obtain ⟨k,_,hk⟩ := exists_min_image (univ : Finset (Fin n))
    (fun i => rest w p i (u i) (u (i+1))) univ_nonempty
  have hnew := grow (u := u) hp.toPacking (hp.rest_mem hw k (u k) (u (k+1)))
    (add_nonneg (hp.nonneg u) (h k).le) (fun i => hk i (mem_univ _))
  have he := hp.bound _ hnew
  rw [sum_change] at he
  exact not_le.mpr (h k) ((add_le_iff_nonpos_right _).mp he)

private theorem row_change (u : Word n) (t : ℝ) (i : Fin n) (a : Bool) :
    (∑ b, rest w (change p u t) i a b) =
      (∑ b, rest w p i a b) - if u i = a then t else 0 := by
  simp_rw [rest_change]
  rw [sum_sub_distrib, ← mul_sum]
  simp [lap, ite_and, ← ite_sum_zero, mul_ite]

/-- An exchange between different laps changes a row of the residual.
All maximum packings have the same residual weight at each state. -/
private theorem unique_change (hp : Maximum A w p) (hw : Balanced w m)
    (hg : ∀ i a b, w i a b ∈ A) {u v : Word n} {t : ℝ}
    (ht : t ∈ A) (ht0 : 0 < t) (htu : t ≤ p u)
    (h : ∀ i, t ≤ rest w p i (v i) (v (i+1)) + t * lap u i (v i) (v (i+1))) :
    v = u := by
  have hu : Packing A w (change p u (-t)) :=
    grow hp.toPacking (A.neg_mem ht) (by linarith)
      (fun i => (neg_nonpos.mpr ht0.le).trans (hp.available i _ _))
  let q := change (change p u (-t)) v t
  have hsum : (∑ z, q z) = ∑ z, p z := by simp [q, sum_change]
  have hq : Maximum A w q := by
    refine ⟨grow hu ht (add_nonneg (hu.nonneg v) ht0.le) ?_, ?_⟩
    · intro i
      rw [rest_change, neg_mul, sub_neg_eq_add]
      exact h i
    · rw [hsum]
      exact hp.bound
  funext i
  by_contra hne
  have h1 := (hp.closed hg).rows (hp.balanced hw) i (u i)
  have h2 := (hq.closed hg).rows (hq.balanced hw) i (u i)
  rw [hsum, ← h1] at h2
  dsimp only [q] at h2
  rw [row_change, row_change, if_neg hne, if_pos rfl] at h2
  linarith

variable {f : Word n}

theorem Twisted.miss (hf : Twisted f) (u : Word n) :
    ∃ i, u (i+1) = !step f i (u i) := by
  by_contra h
  apply hf u
  intro i
  rw [pair_pos]
  by_contra hne
  exact h ⟨i, Bool.eq_not_of_ne (Ne.symm hne)⟩

/-- Each positive lap in a maximum packing misses the two-lap residual in one slot only. -/
theorem Maximum.unique_miss (hp : Maximum A w p) (hw : Balanced w m)
    (hg : ∀ i a b, w i a b ∈ A) (hm : (∑ v, p v) < m)
    (hf : Twisted f) (h0 : ∀ i a, rest w p i a (!step f i a) = 0)
    (u : Word n) (hu : 0 < p u) :
    ∃! i, u (i+1) = !step f i (u i) := by
  obtain ⟨k,hk⟩ := hf.miss u
  obtain ⟨v,hv,hw',hrest⟩ := hf.change k (u k)
  have hmass := hf.on_arc (hp.balanced hw) h0
  let c := (m - ∑ v, p v) / 2
  have hc : c ∈ A := by
    dsimp only [c]
    rw [← hmass k (u k)]
    exact hp.rest_mem hg _ _ _
  let t := min (p u) c
  have ht : t ∈ A := by
    dsimp only [t]
    rcases min_choice (p u) c with h|h
    · exact h.symm ▸ hp.coeff u
    · exact h.symm ▸ hc
  have ht0 : 0 < t := lt_min hu (half_pos (sub_pos.mpr hm))
  have heq : v = u := by
    apply unique_change hp hw hg ht ht0 (min_le_left _ _)
    intro j
    by_cases hj : j = k
    · subst j
      rw [hv,hw',← hk]
      simpa [lap] using hp.available k (u k) (u (k+1))
    · have hr : rest w p j (v j) (v (j+1)) = c := by
        rw [← hrest j hj, hmass]
      rw [hr]
      exact (min_le_right (p u) c).trans
        (le_add_of_nonneg_right (mul_nonneg ht0.le ((lap_balanced u).nonneg _ _ _)))
  subst v
  refine ⟨k,hk,fun j hj => ?_⟩
  exact Classical.byContradiction fun hne =>
    (Bool.ne_not.mpr rfl) ((hrest j hne).trans hj)

#print axioms maximum_exists
#print axioms Maximum.unique_miss

end
end RailRing
