import BranchRows.SixGraph
import BranchRows.Blocks

namespace RailBridge.Branch

open Finset Paired
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

def pairedSixEquiv (d : B × Fin 3 ≃ E × Bool) (t : B → Bool) (z : E → Bool) :
    B × Hub ≃ (E × Bool) × Bool where
  toFun p := (linkAt d t z p.1 p.2, (d (p.1, (sockets (t p.1) p.2).1)).2)
  invFun q := tipAt d t z q.1.1 q.2 q.1.2
  left_inv p := by
    rcases p with ⟨b, v⟩
    exact tipAt_link d t z b v
  right_inv q := by
    rcases q with ⟨⟨e, j⟩, h⟩
    apply Prod.ext
    · exact linkAt_tip d t z e h j
    · simp [tipAt]

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem pairedSix_base (d : B × Fin 3 ≃ E × Bool) (t : B → Bool)
    (z : E → Bool) (q : E × Bool) :
    baseSix (pairedSixEquiv d t z) q = cable d q.1 := by
  rcases q with ⟨e, j⟩
  rfl

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem pairedSix_graph (d : B × Fin 3 ≃ E × Bool) (t : B → Bool)
    (z : E → Bool) : graphSix (pairedSixEquiv d t z) = blocks d t z := by
  funext q
  rcases q with ⟨b, j⟩ | ⟨e, j⟩
  · rfl
  · rfl

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
private theorem pairedSix_distinct (hd : Distinct d) (t : B → Bool) (z : E → Bool) :
    ∀ b : B, Function.Injective
      (fun v : Hub => ((pairedSixEquiv d t z) (b, v)).1) := by
  intro b
  simpa [pairedSixEquiv] using linkAt_injective (d := d) hd t z b

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
private theorem pairedSix_cut (hc : ThreeCuts d) (t : B → Bool) (z : E → Bool) :
    ∀ f, PathSubtour.Nonconstant f →
      6 ≤ boundary (baseSix (pairedSixEquiv d t z)) f := by
  intro f hf
  have hbase : 3 ≤ boundary (cable d) f := by
    simpa only [boundary, card_filter, ne_eq, jump, ite_not] using hc f hf
  have heq : boundary (baseSix (pairedSixEquiv d t z)) f =
      2 * boundary (cable d) f := by
    unfold boundary
    rw [Fintype.sum_prod_type]
    simp only [pairedSix_base, Fintype.sum_bool, two_mul, mul_sum]
  rw [heq]
  omega

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem portsAt_injective (d : B × Fin 3 ≃ E × Bool) (t : B → Bool)
    (z : E → Bool) (b : B) (v : Hub) : Function.Injective (portsAt d t z b v) := by
  have h := portsSix_injective (pairedSixEquiv d t z) b v
  simpa [portsSix, portsAt, pairedSixEquiv] using h

theorem portsAt_star (hd : Distinct d) (t : B → Bool) (z : E → Bool)
    (b : B) (v : Hub) :
    univ.image (portsAt d t z b v) = Paired.star (blocks d t z) (b, v) := by
  have h := portsSix_star (pairedSix_distinct hd t z) b v
  rw [pairedSix_graph d t z] at h
  simpa [portsSix, portsAt, pairedSixEquiv] using h

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem blocks_loopless (hd : Distinct d) (t : B → Bool) (z : E → Bool) :
    ∀ e, (blocks d t z e).1 ≠ (blocks d t z e).2 := by
  have h := graphSix_loopless (pairedSix_distinct hd t z)
  rwa [pairedSix_graph d t z] at h

theorem blocks_degree (hd : Distinct d) (t : B → Bool) (z : E → Bool) :
    ∀ x, (Paired.star (blocks d t z) x).card = 4 := by
  rintro ⟨b, v⟩
  rw [← portsAt_star hd t z b v,
    card_image_of_injective _ (portsAt_injective d t z b v)]
  simp

theorem blocks_six (hd : Distinct d) (hc : ThreeCuts d)
    (t : B → Bool) (z : E → Bool) : SixCuts (blocks d t z) := by
  have h := graphSix_six (pairedSix_distinct hd t z) (pairedSix_cut hc t z)
  rwa [pairedSix_graph d t z] at h

theorem blocks_quartic (hd : Distinct d) (hc : ThreeCuts d)
    (t : B → Bool) (z : E → Bool) : Quartic (blocks d t z) := by
  have h := graphSix_quartic (pairedSix_distinct hd t z) (pairedSix_cut hc t z)
  rwa [pairedSix_graph d t z] at h

theorem blocks_simple (hd : Distinct d) (hc : ThreeCuts d)
    (t : B → Bool) (z : E → Bool) :
    ∀ u v, u ≠ v →
      (Paired.star (blocks d t z) u ∩ Paired.star (blocks d t z) v).card ≤ 1 := by
  cases isEmpty_or_nonempty B
  · intro u
    exact isEmptyElim u.1
  · have hB : 0 < Fintype.card B := Fintype.card_pos
    have hn : 4 ≤ Fintype.card (B × Hub) := by
      rw [Fintype.card_prod]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      omega
    exact (blocks_six hd hc t z).simple (blocks_quartic hd hc t z) hn

#print axioms portsAt_injective
#print axioms portsAt_star
#print axioms blocks_loopless
#print axioms blocks_six
#print axioms blocks_quartic
#print axioms blocks_simple

end

end RailBridge.Branch
