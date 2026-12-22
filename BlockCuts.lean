import PetersenBlocks

/-!
# Six edges on each proper cut

The local computation supplies all bounds for one complete bipartite piece.
The incidence map then joins the local terminal cuts into a cubic rotation.
-/
namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch

noncomputable section

private def outside (z : Point → Bool) := ∑ j, (z (.inl j)).toNat

private def inside (z : Point → Bool) := ∑ i, (z (.inr i)).toNat

private def turns (z : Point → Bool) :=
  ∑ j : Fin 3, jump (z (.inl j)) (z (.inl (j+1)))

private def localBounds (z : Point → Bool) : Prop :=
  turns z ≤ boundary piece z ∧
  (outside z ≤ 1 → 2 * outside z + 2 * min 1 (inside z) ≤ boundary piece z) ∧
  (outside z = 0 → min 6 (4 * inside z) ≤ boundary piece z)

set_option maxHeartbeats 3200000 in
private theorem piece_cut (z : Point → Bool) : localBounds z := by
  have h : ∀ a b c d e f g k l m n : Bool, localBounds
      (Sum.elim ![a,b,c] ![d,e,f,g,k,l,m,n]) := by
    unfold localBounds
    decide +kernel
  have he : z = Sum.elim ![z (.inl 0),z (.inl 1),z (.inl 2)]
      ![z (.inr 0),z (.inr 1),z (.inr 2),z (.inr 3),
        z (.inr 4),z (.inr 5),z (.inr 6),z (.inr 7)] := by
    funext a
    rcases a with j|i
    · fin_cases j <;> rfl
    fin_cases i <;> rfl
  rw [he]
  apply h

variable {B E : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E]

omit [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] in
private theorem network_block_sum (d : B × Fin 3 ≃ E × Bool)
    (z : E ⊕ (B × Fin 8) → Bool) :
    boundary (network d piece) z = ∑ b, boundary piece (z ∘ place d b) := by
  rw [boundary,Fintype.sum_prod_type]
  rfl

omit [DecidableEq B] [Nonempty B] [DecidableEq E] in
private theorem network_boundary_terminal (d : B × Fin 3 ≃ E × Bool)
    (z : E ⊕ (B × Fin 8) → Bool) :
    boundary (fun p : E × Bool => (p.1,(rotation d p).1)) (z ∘ Sum.inl) ≤
      boundary (network d piece) z := by
  rw [network_block_sum,boundary,← Equiv.sum_comp d,Fintype.sum_prod_type]
  refine sum_le_sum fun b _ => ?_
  simpa [turns,place,RailBridge.Branch.rotation_apply] using
    (piece_cut (z ∘ place d b)).1

omit [DecidableEq B] [Nonempty B] [DecidableEq E] in
private theorem network_count_terminal (d : B × Fin 3 ≃ E × Bool)
    (z : E ⊕ (B × Fin 8) → Bool) :
    (∑ b, outside (z ∘ place d b)) = 2 * ∑ e : E, (z (.inl e)).toNat := by
  have h := Equiv.sum_comp d (fun p => (z (.inl p.1)).toNat)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool,← two_mul,← mul_sum] at h
  exact h

omit [DecidableEq B] [Nonempty B] in
private theorem network_few (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d)
    (z : E ⊕ (B × Fin 8) → Bool) (ht : (∑ e : E, (z (.inl e)).toNat) ≤ 1)
    (hz : boundary (network d piece) z < 6) : (∑ a, (z a).toNat) ≤ 1 := by
  have hb (b : B) : outside (z ∘ place d b) ≤ ∑ e : E, (z (.inl e)).toNat := by
    have h := sum_le_univ_sum_of_nonneg
      (s := univ.image (fun j : Fin 3 => (d (b,j)).1))
      (f := fun e => (z (.inl e)).toNat) (fun _ => Nat.zero_le _)
    rw [sum_image (hd b).injOn] at h
    exact h
  rw [network_block_sum] at hz
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ e : E, (z (.inl e)).toNat) + (∑ b, inside (z ∘ place d b)) ≤ 1
  rcases ht.eq_or_lt with ht|ht
  · have h := sum_le_sum (s := univ)
      (fun b _ => (piece_cut (z ∘ place d b)).2.1 ((hb b).trans ht.le))
    rw [sum_add_distrib,← mul_sum,← mul_sum,network_count_terminal,ht] at h
    have hf : ∀ b, inside (z ∘ place d b) = 0 := by
      intro b
      have hh : min 1 (inside (z ∘ place d b)) ≤
          ∑ a, min 1 (inside (z ∘ place d a)) :=
        single_le_sum (f := fun a => min 1 (inside (z ∘ place d a)))
          (fun _ _ => Nat.zero_le _) (mem_univ b)
      omega
    simp [hf,ht]
  · have ha (b) : 4 * inside (z ∘ place d b) ≤ boundary piece (z ∘ place d b) := by
      have hf := (piece_cut (z ∘ place d b)).2.2 (by have := hb b; omega)
      have hj : boundary piece (z ∘ place d b) ≤
          ∑ a, boundary piece (z ∘ place d a) :=
        single_le_sum (f := fun a => boundary piece (z ∘ place d a))
          (fun _ _ => Nat.zero_le _) (mem_univ b)
      omega
    have h := sum_le_sum (s := univ) (fun b _ => ha b)
    rw [← mul_sum] at h
    omega

private theorem count_true {V : Type} [Fintype V] (f : V → Bool) :
    (∑ v, (f v).toNat) = (univ.filter fun v => f v = true).card := by
  rw [card_filter]
  exact sum_congr rfl fun v _ => by cases f v <;> rfl

omit [DecidableEq B] [Nonempty B] in
private theorem network_few_or_few (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d)
    (hc : ThreeCuts d) (z : E ⊕ (B × Fin 8) → Bool)
    (hz : boundary (network d piece) z < 6) :
    (∑ a, (z a).toNat) ≤ 1 ∨ (∑ a, (!z a).toNat) ≤ 1 := by
  let S := univ.filter fun e : E => z (.inl e) = true
  have hcomp : Sᶜ = univ.filter fun e : E => (!z (.inl e)) = true := by
    ext e
    simp [S]
  by_cases h : 2 ≤ S.card
  · right
    apply network_few d hd
    · rw [count_true,← hcomp]
      by_contra! ht
      have hr := six_of_triangles (rotation_three d) (rotation_cut_three d hc) S h ht
      have he : (fun e => decide (e ∈ S)) = z ∘ Sum.inl := by ext; simp [S]
      rw [he] at hr
      exact (not_lt.mpr (hr.trans (network_boundary_terminal d z))) hz
    · simpa [boundary,jump] using hz
  · left
    apply network_few d hd _ _ hz
    rw [count_true]
    exact Nat.le_of_lt_succ (lt_of_not_ge h)

omit [Nonempty B] in
/-- Each cut with two or more vertices on each side has six or more edges. -/
theorem network_six (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d) (hc : ThreeCuts d) :
    SixCuts (network d piece) := by
  intro T ht hcomp
  by_contra! h
  obtain h' | h' := network_few_or_few d hd hc _ h
  · rw [count_true] at h'
    simp at h'
    omega
  rw [count_true] at h'
  have he : (univ.filter fun a => (!decide (a ∈ T)) = true) = Tᶜ := by ext; simp
  rw [he] at h'
  omega

omit [Nonempty B] [Fintype E] in
/-- Each vertex of the incidence network has degree four. -/
theorem network_degree (d : B × Fin 3 ≃ E × Bool) :
    ∀ a, (star (network d piece) a).card = 4 := by
  rintro (e|⟨b,i⟩)
  · rw [piece_ports.star_outside]
    rw [card_image_of_injective _ (piece_ports.lead_inj d e)]
    simp
  · rw [star_inside,card_image_of_injective _ (Prod.mk_right_injective b)]
    exact piece_degree i

omit [Nonempty B] in
private theorem network_small (d : B × Fin 3 ≃ E × Bool)
    (z : E ⊕ (B × Fin 8) → Bool) (hn : PathSubtour.Nonconstant z)
    (hs : (∑ a, (z a).toNat) ≤ 1) : 4 ≤ boundary (network d piece) z := by
  obtain ⟨u,v,h⟩ := hn
  rw [count_true] at hs
  have ht : (univ.filter fun a => z a = true).Nonempty := by
    cases hu : z u
    · exact ⟨v,mem_filter.mpr ⟨mem_univ _,by cases hv : z v <;> simp_all⟩⟩
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨w,hw⟩ := card_eq_one.mp (hs.antisymm (card_pos.mpr ht))
  have hz : z = fun a => decide (a = w) := by
    ext a
    have hf : z a = true ↔ a = w := by simpa using Finset.ext_iff.mp hw a
    cases ha : z a <;> simp [← hf,ha]
  rw [hz,← network_degree d w,Paired.star,card_filter,boundary]
  simp [jump,ite_not]

omit [Nonempty B] in
/-- The incidence network is quartic. -/
theorem network_quartic (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d) (hc : ThreeCuts d) :
    Quartic (network d piece) := by
  refine ⟨network_degree d,?_⟩
  intro z hn
  by_contra! h
  rcases network_few_or_few d hd hc z (by omega) with hs|hs
  · exact not_lt.mpr (network_small d z hn hs) h
  have hn' : PathSubtour.Nonconstant (fun a => !z a) := by
    obtain ⟨u,v,hv⟩ := hn
    exact ⟨u,v,by simpa using hv⟩
  exact not_lt.mpr (show 4 ≤ boundary (network d piece) z by
    simpa [boundary,jump] using network_small d (fun a => !z a) hn' hs) h

omit [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] in
private theorem place_injective (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d) (b : B) :
    Function.Injective (place d b : Point → E ⊕ (B × Fin 8)) := by
  rintro (j|i) (k|l) h
  · exact congrArg Sum.inl ((hd b) (Sum.inl.inj h))
  · contradiction
  · contradiction
  · simpa [place] using h

omit [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] in
/-- The incidence network has no loops. -/
theorem network_loopless (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d) :
    ∀ e, (network d piece e).1 ≠ (network d piece e).2 := by
  rintro ⟨b,l⟩ h
  have hp : (piece l).1 = (piece l).2 := place_injective d hd b h
  exact (show ∀ l, (piece l).1 ≠ (piece l).2 by decide +kernel) l hp

/-- The complete bipartite piece gives a quartic atom for each cubic incidence system. -/
theorem network_atom {B E : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E] {d : B × Fin 3 ≃ E × Bool}
    (hd : Distinct d) (hc : ThreeCuts d) :
    Quartic (network d piece) ∧
      (∀ e, (network d piece e).1 ≠ (network d piece e).2) ∧
      SixCuts (network d piece) :=
  ⟨network_quartic d hd hc,network_loopless d hd,network_six d hd hc⟩

theorem incidence_distinct : Distinct incidence := by
  intro v j k h
  exact Sum.inl.inj (attach_inj v (congrArg Sum.inl h))

theorem incidence_three : ThreeCuts incidence := by
  intro z hn
  have hmark : ∀ v, edgeEnd (incidence (v,0)) = v := by decide +kernel
  have hinc : ∀ v j, edgeEnd (incidence (v,j)) = v := by
    intro v j
    fin_cases j
    · exact hmark v
    · change edgeEnd (incidence (v,1)) = v
      rw [show incidence (v,1) = rotor (incidence (v,0)) by rfl,edgeEnd_rotor,hmark]
    · change edgeEnd (incidence (v,2)) = v
      rw [show incidence (v,2) = rotor (rotor (incidence (v,0))) by rfl,
        edgeEnd_rotor,edgeEnd_rotor,hmark]
  have he : ∀ e b, (incidence.symm (e,b)).1 = edgeEnd (e,b) := by
    intro e b
    calc
      _ = edgeEnd (incidence (incidence.symm (e,b))) := (hinc _ _).symm
      _ = edgeEnd (e,b) := congrArg edgeEnd (incidence.apply_symm_apply (e,b))
  simpa only [cable,he] using Petersen.end_cut z hn

/-- The Petersen core gives the graph with 95 vertices. -/
theorem graph_eq_network : graph = network incidence piece := by
  rfl

theorem six : SixCuts graph := by
  rw [graph_eq_network]
  exact network_six incidence incidence_distinct incidence_three

theorem quartic : Quartic graph := by
  rw [graph_eq_network]
  exact network_quartic incidence incidence_distinct incidence_three

#print axioms network_atom
#print axioms six
#print axioms quartic

end
end Petersen.Blocks
