import CapPairRows

/-!
# A split cover for two short cycles and any number of triangles

The original cap selections determine the port parities. Each selected
row occurs as often as every other row before the choice of connectors.
-/

namespace RailBridge.CapWord

open Finset Subdivision.LineCore Paired
noncomputable section

variable {E I J : Type} [Fintype E] [DecidableEq E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {R : Equiv.Perm (E × Bool)} {U : Word I (E × Bool)} {W : Word J (E × Bool)}

omit [Fintype E] in
private theorem total {k m : ℕ} {F : Fin (3*k) → Finset (E × Bool)}
    (hu : ∀ p, (∑ a, useArc (F a) p) = 2*k) (p : E × Bool) :
    (∑ a : Fin (3*m) × Fin (3*k) × Bool × Bool, useArc (F a.2.1) p) =
      8 * (m * (3*k)) := by
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    smul_eq_mul,← mul_sum,hu]
  ring

/-- A split cover has connected rows, even degrees and the prescribed
frequency of single paths. Each side has mean use at most two thirds. -/
theorem Pair.split_cover [Nonempty I] [Nonempty J] (h : Pair R U W)
    (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1).card)
    (h2 : ∀ p, R (R p) ≠ p) : ∃ n, 0 < n ∧ SplitCover R n := by
  obtain ⟨k,hk,F,hp,hu⟩ := retained_rows hR h4 h2
  obtain ⟨A,hA,dA,q,hq⟩ := collapse R
  letI : Nonempty A := Nonempty.map (fun i => q (U.pos i).1) (inferInstance : Nonempty I)
  obtain ⟨m,hm,T,hc,hT⟩ := h.complete hq h4 hs ht F hp hu
  let n := 4 * (m * (3*k))
  let B := Fin (3*m) × Fin (3*k) × Bool × Bool
  have hB : Fintype.card B = 3*n := by
    simp only [B,n,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  let e := (Fintype.equivFinOfCardEq hB).symm
  let f (a : B) := counts U W F a.2 (T a.1 a.2)
  have hz : ∀ p, (∑ a, useArc (F (e a).2.1) p) ≤ n*2 := by
    intro p
    rw [e.sum_comp (fun a : B => useArc (F a.2.1) p),total hu]
    unfold n
    omega
  obtain ⟨he,ho⟩ := port_parities hR (fun a => F (e a).2.1) (fun a => hp _) hz
    (fun a => f (e a)) (fun a => choice_parity (h.stable _ _) _ _)
  refine ⟨n,by unfold n; positivity,_,he,ho,?_,?_,?_⟩
  · intro a
    exact h.row_connected F _ _ hq (hp _) (hc (e a).1 (e a).2)
  · exact fun a => rowUse_le _ _ _
  intro p
  rw [e.sum_comp (fun a : B => f a p)]
  by_cases ht : p ∈ trianglePorts R
  · have hh (a : B) : f a p = useArc (F a.2.1) p := h.on_triangle F _ _ ht
    simp_rw [hh]
    rw [total hu]
    unfold n
    omega
  obtain ⟨l,rfl⟩ := (h.range p).mpr ht
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (fun a _ => sum_le_sum
    (fun r _ => h.on_word F r (T a r) l))).trans ((hT l).trans ?_)
  unfold n
  omega

#print axioms Pair.split_cover

end
end RailBridge.CapWord
