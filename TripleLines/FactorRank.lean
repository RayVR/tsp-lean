import TripleLines.Repeated
import TripleLines.Tours

/-!
# The price bound for three copies of each factor
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V W E F : Type} [Fintype V] [DecidableEq V] [Fintype W] [Fintype E]
    [DecidableEq E] [Fintype F]
    {g : E ⊕ Fin 3 → V × V} {k : E ⊕ Fin 3 → Fin 4}
    {h : F → W × W} {a : Fin 3 → W × W} {r : Fin 3 → F → Bool}
variable [DecidableEq F] [DecidableEq W]

/-- A price test on the joined graph reduces to one on the host.
Each component deficit in excess of the host uses three other edges. -/
theorem factor_rank (hp : Proper g k)
    (hh : ∀ j b, Connected g (color (cut k j) b))
    (hc : ∀ b, (∀ t, 2 ≤ minority b t) → ∀ d,
      4 ≤ ((univ.filter fun e => k e ≠ d) ∩ changes g b).card)
    (hs : Function.Injective (fun t : Fin 3 × Bool => side (g (.inr t.1)) t.2))
    (hk : Function.Injective (fun u => k (.inr u)))
    (hb : SixRows (Sum.elim h a) (fun j => Sum.elim (r j) (ports (cut k) j)))
    (P : Finset (E ⊕ Fin 3 × Bool ⊕ F)) :
    ∃ (Q : Finset (F ⊕ Fin 3)) (m : ℕ),
      (∑ i : Fin 3 × Bool, repairRank (extend g h a) (color (extendRows (cut k) r i.1) i.2) P) ≤
        (∑ i : Fin 3 × Bool, repairRank (Sum.elim h a)
          (color (Sum.elim (r i.1) (ports (cut k) i.1)) i.2) Q) + m ∧
      Q.card + 3 * m ≤ P.card := by
  classical
  haveI : Nonempty (V ⊕ W) := ⟨.inl (g (.inr 0)).1⟩
  have ht := SixRows.factor_join hp hh hc hs hk hb
  let X (i : Fin 3 × Bool) := color (extendRows (cut k) r i.1) i.2
  let Z (i : Fin 3 × Bool) := color (Sum.elim (r i.1) (ports (cut k) i.1)) i.2
  choose f hf he using fun i => repair_rank_labels (connected_of_four_cuts ht.cuts) (X i) P
  obtain ⟨w,m,hw,hd,hpay,_⟩ := factor_charge hp hh hc hs hk hb P f hf
  let Q := changes (Sum.elim h a) (fun v i => w i v)
  refine ⟨Q,m,?_,hpay⟩
  have hle (i) : deficit (w i) ≤ repairRank (Sum.elim h a) (Z i) Q := by
    apply labels_le_repair_rank (connected_of_four_cuts hb.cuts) (w i)
    intro e hq
    rcases hq with hq|hq
    · exact hw i e hq
    have h : (fun i => w i (Sum.elim h a e).1) = (fun i => w i (Sum.elim h a e).2) :=
      Classical.byContradiction (fun hn => hq (mem_filter.mpr ⟨mem_univ _,hn⟩))
    exact congrFun h i
  have hs' := hd.trans (Nat.add_le_add_right (sum_le_sum (s := univ) (fun i _ => hle i)) m)
  simp only [deficit,he] at hs'
  exact hs'

/-- The inequality for three copies of each row survives an arbitrary
sequence of joins. Only the new piece needs the factor and cut conditions. -/
theorem SixRows.three_copies (hp : Proper g k)
    (hh : ∀ j b, Connected g (color (cut k j) b))
    (hc : ∀ b, (∀ t, 2 ≤ minority b t) → ∀ d,
      4 ≤ ((univ.filter fun e => k e ≠ d) ∩ changes g b).card)
    (hs : Function.Injective (fun t : Fin 3 × Bool => side (g (.inr t.1)) t.2))
    (hk : Function.Injective (fun u => k (.inr u)))
    (hb : SixRows (Sum.elim h a) (fun j => Sum.elim (r j) (ports (cut k) j)))
    (hh₃ : ∀ Q : Finset (F ⊕ Fin 3),
      3 * (∑ i : Fin 3 × Bool, repairRank (Sum.elim h a)
        (color (Sum.elim (r i.1) (ports (cut k) i.1)) i.2) Q) ≤ Q.card)
    (P : Finset (E ⊕ Fin 3 × Bool ⊕ F)) :
    3 * (∑ i : Fin 3 × Bool, repairRank (PairRank.extend g h a)
      (color (extendRows (cut k) r i.1) i.2) P) ≤ P.card := by
  obtain ⟨Q,m,hd,hm⟩ := factor_rank hp hh hc hs hk hb P
  have := hh₃ Q
  omega

#print axioms factor_rank
#print axioms SixRows.three_copies

section

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
    {s : D → V × V} {p : Fin 3 → D → Bool}

omit [Fintype V] [DecidableEq V] in
/-- Six connected rows have zero repair demand at each price level. -/
theorem connected_three (hc : ∀ j b, Connected s (color (p j) b))
    (P : Finset D) :
    3 * (∑ i : Fin 3 × Bool, repairRank s (color (p i.1) i.2) P) ≤ P.card := by
  have hall : Connected s univ := connected_mono (hc 0 true) (subset_univ _)
  have hz (i : Fin 3 × Bool) : repairRank s (color (p i.1) i.2) P = 0 :=
    (repairRank_eq_zero_iff hall _ _).mpr (connected_mono (hc _ _) subset_union_left)
  simp [hz]

/-- One can select the next triple from all edges of the result.
The names and the order of the two ends can change before the next join. -/
theorem SixRows.rename_three (ht : SixRows s p) (ρ : A ≃ D) (x : A → Bool)
    (h₃ : ∀ Q : Finset D, 3 * (∑ i : Fin 3 × Bool, repairRank s (color (p i.1) i.2) Q) ≤ Q.card)
    (P : Finset A) :
    3 * (∑ i : Fin 3 × Bool, repairRank (fun e => if x e then (s (ρ e)).swap else s (ρ e))
      (color (p i.1 ∘ ρ) i.2) P) ≤ P.card := by
  let g' e := if x e then (s (ρ e)).swap else s (ρ e)
  have ha : Connected g' univ := connected_of_four_cuts ((ht.reindex ρ).orient x).cuts
  have hb := connected_of_four_cuts ht.cuts
  let Q := P.map ρ.toEmbedding
  have hle (i : Fin 3 × Bool) : repairRank g' (color (p i.1 ∘ ρ) i.2) P ≤
      repairRank s (color (p i.1) i.2) Q := by
    by_cases hv : Nonempty V
    · obtain ⟨f,hf,he⟩ := repair_rank_labels ha (color (p i.1 ∘ ρ) i.2) P
      rw [← he]
      apply labels_le_repair_rank hb
      intro e he'
      obtain ⟨u,rfl⟩ := ρ.surjective e
      have hf' := hf u (by simpa [color,Q] using he')
      unfold g' at hf'
      split at hf' <;> first | exact hf' | exact hf'.symm
    have hempty : IsEmpty V := not_nonempty_iff.mp hv
    have hc : Connected g' (color (p i.1 ∘ ρ) i.2 ∪ Pᶜ) := fun _ _ v => isEmptyElim v
    rw [(repairRank_eq_zero_iff ha _ _).mpr hc]
    exact Nat.zero_le _
  have hc := (Nat.mul_le_mul_left 3 (sum_le_sum (s := univ) (fun i _ => hle i))).trans (h₃ Q)
  simpa only [Q,card_map] using hc

open TSPRealTours FractionalCuts

/-- With three copies of each row, the initial load is nine.
Each edge can supply one doubled connector. -/
theorem SixRows.eighteen [Nontrivial V] (ht : SixRows s p)
    (h₃ : ∀ Q : Finset D, 3 * (∑ i : Fin 3 × Bool, repairRank s (color (p i.1) i.2) Q) ≤ Q.card)
    (o : V) :
    ∃ l : Fin 3 × Fin 3 × Bool → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / 18 ≤ 11 / 9 * objective c (graphPoint 4 s) := by
  obtain ⟨L,hL,hcost⟩ := paired_tours (connected_of_four_cuts ht.cuts) ht.even o 3
    (fun _ => 1) (by
      intro Q
      simpa only [sum_const,smul_eq_mul,mul_one] using h₃ Q)
  refine ⟨L,hL,fun c cs cz cn ct => ?_⟩
  have hs := hcost c cs cz cn ct
  rw [← mul_sum] at hs
  rw [graphPoint_cost _ _ _ cs]
  push_cast at hs
  linarith only [hs]

#print axioms SixRows.rename_three
#print axioms SixRows.eighteen

end

end
end RailBridge.PairRank
