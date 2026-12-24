import MarkCircuit

/-!
# The remaining triangles in the graph with split vertices

Each triangle below the circuit price bound forms one component.
Its edges have the same price. Each pair has different colors with
probability two thirds.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u v : V} {d e : E} {A : Finset E}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ : ℝ}

omit [Fintype V] in
private theorem PairCharges.split_degree (P : PairCharges g u C) {m : V → Fin 3}
    {B : Finset V} (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hv : v ∉ B) (b : Bool) :
    (star (P.split m B) (v,b)).card = 2 := by
  let G := P.split m B
  have h₂ : (star G (v,true)).card = 2 := by
    rw [P.split_star hv,card_pair ((P.inj v).ne (Fin.succ_ne_zero _).symm)]
  cases b
  · have hl' (e) : (G e).1 ≠ (G e).2 := fun h => hl e (congrArg Prod.fst h)
    have he : star G (v,false) = star g v \ star G (v,true) := by
      ext e
      simp only [mem_sdiff,star_iff hl',star_iff hl]
      have hx : ∀ a c : V × Bool, a.1 ≠ c.1 →
          (a = (v,false) ∨ c = (v,false) ↔
          (a.1 = v ∨ c.1 = v) ∧ ¬ (a = (v,true) ∨ c = (v,true))) := by
        rintro ⟨a,_|_⟩ ⟨c,_|_⟩ h <;> by_cases ha : a = v <;>
          by_cases hc : c = v <;> simp [ha,hc] at h ⊢
      exact hx _ _ (hl e)
    have hs : star G (v,true) ⊆ star g v := by
      intro e he
      rw [star_iff hl'] at he
      exact (star_iff hl).mpr (he.imp (congrArg Prod.fst) (congrArg Prod.fst))
    change (star G (v,false)).card = 2
    rw [he,card_sdiff hs,hg.degree,h₂]
  exact h₂

/-- The split leaves no edge from the circuit to any other vertex. -/
theorem PairCharges.isolated_circuit (P : PairCharges g u C) {m : V → Fin 3}
    {B : Finset V} (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : Circuit (P.split m B) A) (hp : ∀ v ∈ vertices g A, v ∉ B) :
    ∀ z ∈ vertices (P.split m B) A, star (P.split m B) z ⊆ A := by
  let G := P.split m B
  have hl' (e) : (G e).1 ≠ (G e).2 := fun h => hl e (congrArg Prod.fst h)
  rintro ⟨v,b⟩ hv
  have hv' : v ∈ vertices g A := by
    obtain ⟨d,hd⟩ := (vertex_iff hl').mp hv
    obtain ⟨hd,hs⟩ := mem_inter.mp hd
    rw [star_iff hl'] at hs
    exact (vertex_iff hl).mpr ⟨d,mem_inter.mpr ⟨hd,
      (star_iff hl).mpr (hs.imp (congrArg Prod.fst) (congrArg Prod.fst))⟩⟩
  have he : A ∩ star G (v,b) = star G (v,b) := eq_of_subset_of_card_le inter_subset_right
    (by rw [ha.degree hl' hv,P.split_degree hg hl (hp v hv')])
  exact inter_eq_right.mp he

private theorem common_end (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : Circuit g A) (h3 : A.card = 3) (hd : d ∈ A) (he : e ∈ A) :
    ∃ v, d ∈ star g v ∧ e ∈ star g v := by
  let S (i : E) : Finset V := {(g i).1,(g i).2}
  have hs (i) (hi : i ∈ A) : S i ⊆ vertices g A := by
    simp [S,insert_subset_iff,(ends_mem (g := g) hi).1,(ends_mem (g := g) hi).2]
  have hint : ¬Disjoint (S d) (S e) := by
    intro h
    have hc := card_le_card (union_subset (hs d hd) (hs e he))
    rw [card_union_of_disjoint h,← ha.card hl,h3,card_pair (hl d),card_pair (hl e)] at hc
    omega
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hint
  exact ⟨v,by simpa [star_iff hl,S,eq_comm] using hv,by simpa [star_iff hl,S,eq_comm] using hv'⟩


/-- If all three turns of an interior triangle have positive
coefficient, the first two edges above a price level force the third. -/
theorem BalancedTest.triangle_prices {W : Type} {G : E → W × W}
    (h : BalancedTest g u r s w (fun y => ∑ t, C t y) ρ p x H)
    (hs : TightStars g {u} C p x) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hG : ∀ X, Connected G X ↔ Away g u X) (hE : EvenState G A)
    (ha : Circuit g A) (h3 : A.card = 3) (ho : ∀ e ∈ A, e ∉ star g u)
    (hc : ∀ v ∈ vertices g A,
      0 < C v (fun _ => false) + 2 * C v (fun e => decide (e ∈ A))) :
    ∀ d ∈ A, ∀ e ∈ A, d ≠ e → w d = w e ∧ sep p x d e = 2/3 := by
  let Y d := decide (d ∈ A)
  have hY : color Y true = A := by ext; simp [Y,color]
  have hy : Parity g Y := by
    intro v
    have hh := degree_even ha.even v
    rw [inter_comm,← filter_mem_eq_inter,card_filter] at hh
    convert hh using 1
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : d ∈ A <;> simp [Y,hd]
  have hsep (d) (hd : d ∈ A) (e) (he : e ∈ A) (hne : d ≠ e) : sep p x d e = 2/3 := by
    obtain ⟨v,hdv,hev⟩ := common_end hl ha h3 hd he
    have hv := (vertex_iff hl).mpr (show (A ∩ star g v).Nonempty from ⟨d,mem_inter.mpr ⟨hd,hdv⟩⟩)
    have ht : color Y true ∩ star g v = {d,e} := by
      rw [hY]
      exact (eq_of_subset_of_card_le (by simp [insert_subset_iff,hd,hdv,he,hev])
        (by rw [card_pair hne,ha.degree hl hv])).symm
    obtain ⟨b,hb,hb'⟩ := hg.outside_turn ht hne
    exact hs.turn_sep h.even (fun h => ho d hd (h ▸ hdv)) hy hdv hev hb hne
      (by simp [Y,hd]) (by simp [Y,he]) hb' (hc _ hv)
  have hle (d) (hd : d ∈ A) (e) (he : e ∈ A) (hne : d ≠ e) : w d ≤ w e := by
    by_contra! hh
    obtain ⟨f,hf,hf'⟩ := exists_mem_not_mem_of_card_lt_card
      (show ({d,e} : Finset E).card < A.card by rw [card_pair hne,h3]; decide)
    simp only [mem_insert,mem_singleton,not_or] at hf'
    obtain ⟨b,hb,hbd,hbf,hpos⟩ := h.other_paid hG hE hd hf (Ne.symm hf'.1)
      (by linarith only [hsep d hd f hf (Ne.symm hf'.1),h.high]) (h.prices.1 e) hh
    have heq : A = {d,e,f} := by
      symm
      exact eq_of_subset_of_card_le (by simp [insert_subset_iff,hd,he,hf])
        (by rw [h3,card_insert_of_not_mem (by simp [hne,(Ne.symm hf'.1)]),card_pair (Ne.symm hf'.2)])
    have hbe : b = e := by simpa [heq,hbd,hbf] using hb
    exact lt_irrefl _ (hbe ▸ hpos)
  exact fun d hd e he hne => ⟨le_antisymm (hle d hd e he hne) (hle e he d hd hne.symm),
    hsep d hd e he hne⟩

#print axioms PairCharges.isolated_circuit
#print axioms BalancedTest.triangle_prices

end
end RailBridge.Paired
