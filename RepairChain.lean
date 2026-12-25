import AffordableTest
import LevelOrder

/-!
# The repair budget as a condition on nested sets

For each member of a chain, count components after contraction of
all other edges. The distribution may change with the chain.
Only chains that are tight for one distribution can obstruct the
full repair budget. The smaller chains can all have different solutions.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E I J : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Nonempty W] [Fintype I] [Fintype J]
    {g : E → V × V} {G : E → W × W} {u : V} {r : Fin 4 → E} {s : Fin 4}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

omit [Fintype W] [DecidableEq W] [Nonempty W] in
/-- The same distribution satisfies the rank budget for all sets. -/
theorem AffordableTest.rank_le (h : AffordableTest g u r s p x H)
    (hall : Connected G univ) (hg : ∀ S, Connected G S ↔ Away g u S) (P : Finset E) :
    (∑ i, p i * ∑ b, (repairRank G (color (x i) b) P : ℝ)) ≤ P.card / 6 := by
  rw [show (P.card : ℝ) / 6 = 1 / 6 * P.card by ring]
  exact rank_bound_of_load hall hg h.mass.1 h.away h.bound P

/-- A failure requires a chain with one common tight rate above one sixth.
Each proper subchain admits a distribution within budget. An alternative
for a chain needs neither repair sets nor a price vector. -/
theorem affordable_iff_rank_chains [Nonempty E] (hall : Connected G univ)
    (hg : ∀ S, Connected G S ↔ Away g u S) (r : Fin 4 → E) (s : Fin 4)
    (z : J → (E → Bool) → ℝ) :
    let legal := fun {I : Type} [Fintype I] (p : I → ℝ) (x : I → E → Bool) =>
      p ∈ stdSimplex ℝ I ∧ (∀ i, Parity g (x i)) ∧
      RootMass s p (fun i => cutState (x i ∘ r)) ∧ ∀ j, (∑ i, p i * z j (x i)) ≤ 0
    let cost := fun {I : Type} [Fintype I] (p : I → ℝ) (x : I → E → Bool) (P : Finset E) =>
      ∑ i, p i * ∑ b, (repairRank G (color (x i) b) P : ℝ)
    let passes (L : Finset (Finset E)) := ∃ (I : Type) (_ : Fintype I) (p : I → ℝ)
      (x : I → E → Bool), legal p x ∧ ∀ P ∈ L, cost p x P ≤ P.card / 6
    (∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool) (H : I → Finset E),
      AffordableTest g u r s p x H ∧ ∀ j, (∑ i, p i * z j (x i)) ≤ 0) ↔
    passes ∅ ∧
    ∀ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool) (ρ : ℝ), legal p x →
      1/6 < ρ → (∀ Q, cost p x Q ≤ ρ * Q.card) →
      ∀ L : Finset (Finset E), L.Nonempty → (∀ P ∈ L, ∀ Q ∈ L, P ⊆ Q ∨ Q ⊆ P) →
      (∀ P ∈ L, P.Nonempty ∧ cost p x P = ρ * P.card ∧
        ∀ K ⊆ P, K.Nonempty → ∀ a : E → ℕ, Function.Injective a → ∀ B ⊆ K,
          (∀ e ∈ B,
            let T := K.filter fun t => a t < a e
            repairRank G (insert e T) P < repairRank G T P ∧
            ∃ f, 2/3 ≤ sep p x e f ∧
              repairRank G (insert e (insert f T)) P = repairRank G (insert f T) P) →
          K.card + 4 * B.card + 6 * repairRank G K P < 6 * repairRank G ∅ P) →
      (∀ P ∈ L, passes (L.erase P)) → passes L := by
  classical
  intro legal cost passes
  constructor
  · rintro ⟨I,hI,p,x,H,h,hz⟩
    have ha (L) : passes L := ⟨I,hI,p,x,⟨h.mass,h.even,h.root,hz⟩,fun P _ => h.rank_le hall hg P⟩
    exact ⟨ha _,fun _ _ _ _ _ _ _ _ L _ _ _ _ => ha L⟩
  rintro ⟨hempty,hext⟩
  rw [← affordable_iff]
  intro v hv b hb
  by_contra! hbad
  have hzero (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
      ∃ i y F, testRows g u r s i y F ∧ (∑ k, ∑ j, a j * z j (y k)) ≤ 0 := by
    obtain ⟨I,hI,p,x,⟨hp,he,hr,hz⟩,_⟩ := hempty
    have hw (i : I) (d : Bool) : Away g u (color (x i) d ∪ univ) :=
      (hg _).mp (connected_mono hall subset_union_right)
    obtain ⟨i,y,F,ht,hc⟩ := hr.select_test hp he hw (fun _ => 0) (fun y => ∑ j, a j * z j y)
    simp only [sum_const_zero,mul_zero,zero_add] at hc
    rw [mean_exchange p a (fun i j => z j (x i))] at hc
    exact ⟨i,y,F,ht,hc.trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha _) (hz _)))⟩
  obtain ⟨w,a,ρ,I,hI,p,x,H,ha,h,hz,_⟩ := balance_test z hzero hv hb hbad
  let C := univ.filter fun P : Finset E =>
    P.Nonempty ∧ ∃ t : ℝ, 0 ≤ t ∧ ∀ e, e ∈ P ↔ t < w e
  have hf : ¬ passes C := by
    rintro ⟨U,hU,q,y,⟨hq,he,hr,hz'⟩,hle⟩
    obtain ⟨t,P,ht,hp,hne,hrank⟩ := h.alternative_rank hall hg hq he hr
    have hcharge : (∑ i, q i * ∑ j, a j * z j (y i)) ≤ 0 := by
      rw [mean_exchange q a (fun i j => z j (y i))]
      exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha _) (hz' _)
    have hlo := hrank.trans (hle P (mem_filter.mpr ⟨mem_univ _,hne,t,ht,hp⟩))
    have hpos : (0:ℝ) < P.card := by exact_mod_cast hne.card_pos
    linarith only [hlo,mul_lt_mul_of_pos_right h.high hpos,mul_nonpos_of_nonpos_of_nonneg hcharge hpos.le]
  let S := C.powerset.filter fun L => ¬ passes L
  obtain ⟨L,hL,hmin⟩ := exists_min_image S card ⟨C,mem_filter.mpr ⟨mem_powerset_self _,hf⟩⟩
  obtain ⟨hsub,hfail⟩ := mem_filter.mp hL
  have hc := mem_powerset.mp hsub
  have hn : L.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl; contradiction)
  apply hfail
  refine hext I hI p x ρ ⟨h.mass,h.even,h.root_mass,hz⟩ h.high
    (h.rank_bound hall hg) L hn ?_ ?_ ?_
  · intro P hP Q hQ
    obtain ⟨_,t,_,ht⟩ := (mem_filter.mp (hc hP)).2
    obtain ⟨_,t',_,ht'⟩ := (mem_filter.mp (hc hQ)).2
    rcases le_total t t' with hle|hle
    · exact .inr fun e he => (ht e).mpr (hle.trans_lt ((ht' e).mp he))
    exact .inl fun e he => (ht' e).mpr (hle.trans_lt ((ht e).mp he))
  · intro P hP
    obtain ⟨hne,t,ht,hp⟩ := (mem_filter.mp (hc hP)).2
    exact ⟨hne,h.level_eq hall hg ht hp,fun _ hK hne' _ ha' _ hB hpair =>
      h.order_count hall hg ht hp hK hne' ha' hB hpair⟩
  intro P hP
  by_contra hnot
  exact not_le.mpr (card_erase_lt_of_mem hP) (hmin _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans hc),hnot⟩))

#print axioms affordable_iff_rank_chains
end
end RailBridge.Paired
