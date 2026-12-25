import SpareMatchingEdges
import JointRankLaw

/-!
# Four disjoint repairs that omit two triangles

The two protected triangles can depend on the matching and the choices
at its ends. An edge in a repair is absent from the odd set. The four
repairs together use an available edge at most one time.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3*k) → Finset I}

/-- Each of four choices connects one specified odd set. -/
theorem four_triangle_repairs
    (htri : ∀ p, R (R (R p)) = p)
    (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (j : Fin (3*k)) (o : I → Bool) (r s : I × Bool) :
    ∃ H : Bool × Bool → Finset (I × Bool),
      (∀ b, Connected (edge R) ((univ.filter fun p => oddBit R (D j) o p) ∪ H b)) ∧
      (∀ b, ∀ p ∈ H b, available R (D j) o p = true ∧ ¬ Same R r p ∧ ¬ Same R s p) ∧
      ∀ p, (univ.filter fun b => p ∈ H b).card ≤ 1 := by
  let B : Finset I := {(mark R (D j) r).1, (mark R (D j) s).1}
  obtain ⟨T,hdis,ht,htree⟩ := matching_connections hd hfreq h3 j B card_le_two
  let H (b : Bool × Bool) := univ.filter fun p =>
    available R (D j) o p = true ∧ (mark R (D j) p).1 ∈ T b.1 ∧ decide (p.1 ∈ D j) = b.2
  refine ⟨H,?_,?_,?_⟩
  · rintro ⟨b,c⟩
    apply repair_at_heads htri (hd j) (htree b)
    intro i hi
    let p := (i,!(o i))
    have hm : p.1 ∈ D j := (mem_sdiff.mp (ht b hi)).1
    have hp : mark R (D j) p = p := by simp [mark,hm]
    have ha : active R (D j) o p = false := by
      unfold active
      rw [hp]
      simp [p]
    obtain ⟨hn,hq⟩ : (R p).1 ∉ D j ∧ (R (R p)).1 ∉ D j := by
      rcases matching_cases (hd j) p with h|h|h
      · exact h.2
      · exact (h.1 hm).elim
      exact (h.1 hm).elim
    change p ∈ H (b,c) ∨ R (R p) ∈ H (b,c)
    cases c
    · right
      have ha' : active R (D j) o (R (R p)) = false := by
        simpa only [active,mark_rotate_two htri (hd j)] using ha
      simp only [H,mem_filter,mem_univ,available,ha',htri,mark_rotate_two htri (hd j),hp]
      simp [hn,hq,show p.1 ∈ T b from hi]
    left
    simp [H,available,ha,hq,hp,hm,show p.1 ∈ T b from hi]
  · intro b p hp
    obtain ⟨ha,hb,_⟩ := (mem_filter.mp hp).2
    have hn := (mem_sdiff.mp (ht b.1 hb)).2
    have hsame (q) (h : Same R q p) : mark R (D j) p = mark R (D j) q := by
      rcases h with rfl|rfl|rfl
      · rfl
      · exact mark_rotate htri (hd j) _
      exact mark_rotate_two htri (hd j) _
    exact ⟨ha,fun h => hn (by simp [B,hsame r h]),fun h => hn (by simp [B,hsame s h])⟩
  intro p
  apply card_le_one_iff.mpr
  rintro ⟨b,c⟩ ⟨b',c'⟩ h₁ h₂
  obtain ⟨_,hb,hc⟩ := (mem_filter.mp (mem_filter.mp h₁).2).2
  obtain ⟨_,hb',hc'⟩ := (mem_filter.mp (mem_filter.mp h₂).2).2
  refine Prod.ext ?_ (hc.symm.trans hc')
  change b = b'
  change _ ∈ T b at hb
  change _ ∈ T b' at hb'
  cases b <;> cases b'
  · rfl
  · exact (disjoint_left.mp hdis hb hb').elim
  · exact (disjoint_left.mp hdis hb' hb).elim
  rfl

/-- A uniform choice of the four repairs gives probability at most one twelfth on each edge. -/
theorem protected_triangle_law
    (htri : ∀ p, R (R (R p)) = p)
    (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (r s : Fin (3*k) × (I → Bool) → I × Bool) :
    ∃ H : Bool × Bool → Fin (3*k) × (I → Bool) → Finset (I × Bool),
      (∀ b x, Connected (edge R) ((univ.filter fun p => oddBit R (D x.1) x.2 p) ∪ H b x)) ∧
      (∀ b x, ∀ p ∈ H b x, oddBit R (D x.1) x.2 p = false ∧
        ¬ Same R (r x) p ∧ ¬ Same R (s x) p) ∧
      ∀ p, (∑ b, Use law (H b) p) / 4 ≤ 1 / 12 := by
  choose F hF he hu using fun x =>
    four_triangle_repairs htri hd hfreq h3 x.1 x.2 (r x) (s x)
  refine ⟨fun b x => F x b,fun b x => hF x b,?_,?_⟩
  · intro b x p hp
    obtain ⟨ha,hr⟩ := he x b p hp
    unfold available at ha
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at ha
    exact ⟨by simp [oddBit,ha.1,ha.2],hr⟩
  intro p
  have hs : (∑ b, Use law (fun x => F x b) p) ≤ 1 / 3 := by
    rw [← available_mean hk hfreq R p Prod.snd (fun _ _ => rfl)]
    unfold Use
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    have hx : 0 ≤ law x := by unfold law; positivity
    refine mul_le_mul_of_nonneg_left ?_ hx
    split
    · exact_mod_cast hu x p
    next ha =>
      have hh : (univ.filter fun b => p ∈ F x b) = ∅ := by
        rw [eq_empty_iff_forall_not_mem]
        exact fun b hb => ha (he x b p (mem_filter.mp hb).2).1
      simp [hh]
  linarith only [hs]

#print axioms four_triangle_repairs
#print axioms protected_triangle_law

end
end CutParityLaw.Triangles
