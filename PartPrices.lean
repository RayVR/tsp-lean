import PartSix
import InteriorEdgeRank
import CompatiblePartitions

/-!
# A price test with one count at each level

Delete the root and contract the edges at or below the level.
Count one unit for each part and one more unit for each even part.
A single inequality for this count suffices for the sum of the three split prices.
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {k : E → Fin 4} {w : E → ℝ}

def charge (a : E → V × V) (P : Finset E) : ℕ :=
  let L := clusters a Pᶜ univ
  L.parts.card + evenCount (HalfCuts.label L)

theorem free_labels (a : E → V × V) (P : Finset E) :
    Flat a Pᶜ (HalfCuts.label (clusters a Pᶜ univ)) := by
  let L := clusters a Pᶜ univ
  intro e he
  have hmem : (a e).2 ∈ L.part (a e).1 := by
    rw [mem_part]
    exact ⟨mem_univ _,mem_univ _,fun b hb => hb e (mem_inter.mpr ⟨he,by simp⟩)⟩
  exact Subtype.ext (L.part_eq_of_mem (L.part_mem.mpr (mem_univ _)) hmem).symm

theorem respects_free {Y : Type} [DecidableEq Y] {a : E → V × V} {P S : Finset E} {f : V → Y}
    (hf : ∀ e, e ∈ S ∨ e ∉ P → f (a e).1 = f (a e).2) :
    Respects a (HalfCuts.label (clusters a Pᶜ univ)) S f := by
  refine ⟨fun e he => hf e (Or.inl he),?_⟩
  intro v u he
  let L := clusters a Pᶜ univ
  have hp : L.part v = L.part u := congrArg Subtype.val he
  have hm : u ∈ L.part v := hp.symm ▸ L.mem_part_self.mpr (mem_univ u)
  have ht := (mem_part.mp hm).2.2 (fun x => decide (f x = f u)) (by
    intro e h
    dsimp only
    rw [hf e (Or.inr (mem_compl.mp (mem_inter.mp h).1))])
  simpa using ht

theorem level_repair (hg : Quartic g) (hp : Proper g k) (ht : Triples g k)
    (r : V) (hw : ∀ e, 0 ≤ w e)
    (hlevel : ∀ t : ℝ, 0 ≤ t → let P := univ.filter fun e => t < w e
      2 * charge (interior g r) P ≤ P.card + 2) :
    ∃ H : Fin 3 → Finset E,
      (∀ j v b, Connected (interior g v) (color (cut k j) b ∪ H j)) ∧
      2 * (∑ j, ∑ e ∈ H j, w e) ≤ ∑ e, w e := by
  have h (t : ℝ) (ht' : 0 ≤ t) (P : Finset E) (he : P = univ.filter (fun e => t < w e))
      (f : Fin 3 × Bool → V → V)
      (hf : ∀ i e, e ∈ color (cut k i.1) i.2 ∨ e ∉ P →
        f i (interior g r e).1 = f i (interior g r e).2) :
      (∑ i, (1:ℝ)/3 * (((univ.image (f i)).card - 1 : ℕ) : ℝ)) ≤ ∑ _ ∈ P, (1:ℝ)/6 := by
    let L := clusters (interior g r) Pᶜ univ
    have hr := interior_deficits hg hp ht r (HalfCuts.label_surjective L)
      (f := f) (fun i => respects_free (hf i))
    rw [Fintype.card_coe] at hr
    have hb : 2 * (L.parts.card + evenCount (HalfCuts.label L)) ≤ P.card + 2 := by
      change 2 * charge (interior g r) P ≤ P.card + 2
      rw [he]
      exact hlevel t ht'
    have hc : 2 * (∑ i, deficit (f i)) ≤ P.card := by omega
    have hc' : (2:ℝ) * (∑ i, ((deficit (f i) : ℕ) : ℝ)) ≤ P.card := by exact_mod_cast hc
    rw [← mul_sum,sum_const,nsmul_eq_mul]
    unfold deficit at hc'
    linarith only [hc']
  obtain ⟨H,hH,hw'⟩ := repair_levels (x := cut k) (p := fun _ => 1/3) hg r
    (fun _ => by norm_num) hw h
  rw [← mul_sum] at hw'
  exact ⟨H,hH,by linarith only [hw']⟩

theorem split_of_repair (hp : Proper g k) {H : Fin 3 → Finset E}
    (hH : ∀ j v b, Connected (interior g v) (color (cut k j) b ∪ H j))
    (hcost : 2 * (∑ j, ∑ e ∈ H j, w e) ≤ ∑ e, w e)
    (C : V → (E → Bool) → ℝ) (hC : ∀ v, StarPrice (Paired.star g (some v)) (C v)) :
    ∃ (a : Fin 4 → E) (x : Fin 3 → E → Bool) (H : Fin 3 → Finset E),
      Ports g a ∧ (∀ j, Parity g (x j)) ∧ (∀ j, cutState (x j ∘ a) = j.succ) ∧
      (∀ j v b, Connected (interior g v) (color (x j) b ∪ H j)) ∧
      (∑ j, (6 * (∑ e ∈ H j, w e) + (∑ v, C v (x j)) - ∑ e, w e)) ≤ 0 := by
  obtain ⟨a,ha,hs,hk⟩ := hp none
  refine ⟨a,cut k,H,⟨ha,hs⟩,hp.parity,?_,hH,?_⟩
  · intro j
    rw [show cut k j ∘ a = pattern j.succ from funext fun i => by simp [cut,hk]]
    exact pattern_state _
  · have hsum : (∑ j, ∑ v, C v (cut k j)) ≤ 0 := by
      rw [sum_comm]
      exact sum_nonpos fun v _ => hp.split _ (hC v)
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_fin]
    push_cast
    linarith only [hsum,hcost]

/-- The three split responses meet the sum inequality for all admissible vertex prices. -/
theorem split_prices (hg : Quartic g) (hp : Proper g k) (ht : Triples g k)
    (r : V) (hw : ∀ e, 0 ≤ w e)
    (hlevel : ∀ t : ℝ, 0 ≤ t → let P := univ.filter fun e => t < w e
      2 * charge (interior g r) P ≤ P.card + 2)
    (C : V → (E → Bool) → ℝ) (hC : ∀ v, StarPrice (Paired.star g (some v)) (C v)) :
    ∃ (a : Fin 4 → E) (x : Fin 3 → E → Bool) (H : Fin 3 → Finset E),
      Ports g a ∧ (∀ j, Parity g (x j)) ∧ (∀ j, cutState (x j ∘ a) = j.succ) ∧
      (∀ j v b, Connected (interior g v) (color (x j) b ∪ H j)) ∧
      (∑ j, (6 * (∑ e ∈ H j, w e) + (∑ v, C v (x j)) - ∑ e, w e)) ≤ 0 := by
  obtain ⟨H,hH,hcost⟩ := level_repair hg hp ht r hw hlevel
  exact split_of_repair hp hH hcost C hC

#print axioms level_repair
#print axioms split_prices
end
end RailBridge.PairRank
