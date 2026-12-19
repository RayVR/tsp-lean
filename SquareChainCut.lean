import SquarePorts
import SquareCapCuts

/-!
# Cut bounds for subdivided square rails

Internal chain changes and endpoint crossings together give each cut four marks.
-/

namespace RailBridge.Subdivision

open Finset

private def low {n : ℕ} (s : Fin (n - 1)) : Fin n := ⟨s, by omega⟩

private def high {n : ℕ} (s : Fin (n - 1)) : Fin n := ⟨s + 1, by omega⟩

private def chainMark {B : Type} {n : ℕ}
    (x : (B × Fin (n - 1)) × Bool) : (B × Fin n) × Bool :=
  if x.2 then ((x.1.1, high x.1.2), false)
  else ((x.1.1, low x.1.2), true)

private theorem chainMark_injective {B : Type} {n : ℕ} :
    Function.Injective (chainMark : (B × Fin (n - 1)) × Bool →
      (B × Fin n) × Bool) := by
  rintro ⟨⟨b, s⟩, k⟩ ⟨⟨c, t⟩, l⟩ h
  cases k <;> cases l <;> simp [chainMark, low, high] at h
  · rcases h with ⟨rfl, h⟩
    congr
    exact Fin.ext h
  · rcases h with ⟨rfl, h⟩
    congr
    exact Fin.ext h

private theorem unique_change_endpoints {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → Bool) (s : Fin (n - 1))
    (hs : z (low s) ≠ z (high s))
    (hu : ∀ t : Fin (n - 1), z (low t) ≠ z (high t) → t = s) :
    z ⟨0, by omega⟩ ≠ z ⟨n - 1, by omega⟩ := by
  have hstep (t : Fin (n - 1)) (ht : t ≠ s) : z (low t) = z (high t) := by
    by_contra hne
    exact ht (hu t hne)
  have hprefix : ∀ m (hm : m ≤ s.val),
      z ⟨m, by omega⟩ = z ⟨0, by omega⟩ := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
        let t : Fin (n - 1) := ⟨m, by omega⟩
        have ht : t ≠ s := by
          intro h
          have := congrArg Fin.val h
          simp [t] at this
          omega
        have he := hstep t ht
        have hp := ih (by omega)
        simpa [t, low, high] using he.symm.trans hp
  have hsuffix : ∀ m (hlo : s.val + 1 ≤ m) (hhi : m < n),
      z ⟨m, hhi⟩ = z (high s) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hlo hhi
        by_cases heq : m = s.val + 1
        · subst m
          rfl
        · let t : Fin (n - 1) := ⟨m - 1, by omega⟩
          have ht : t ≠ s := by
            intro h
            have := congrArg Fin.val h
            simp [t] at this
            omega
          have he := hstep t ht
          have hp := ih (m - 1) (by omega) (by omega) (by omega)
          have hfin : high t = ⟨m, hhi⟩ := Fin.ext (by simp [t, high]; omega)
          rw [← hfin]
          exact he.symm.trans hp
  intro hend
  have hp := hprefix s.val (by omega)
  have hq := hsuffix (n - 1) (by omega) (by omega)
  apply hs
  exact hp.trans (hend.trans hq)

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Subdivision of each rail preserves the four-edge cut bound. -/
theorem square_chain_cut (n : ℕ) (hn : 2 ≤ n)
    (R : Equiv.Perm (B × Bool))
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (h4 : ∀ g : B → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card)
    (i : B × Bool → (B × Fin n) × Bool)
    (hi : ∀ p, i p = ((p.1, if p.2 then ⟨n - 1, by omega⟩ else ⟨0, by omega⟩), p.2))
    (a : Equiv.Perm ((B × Fin n) × Bool))
    (ha : ∀ p, a (i p) = i (R p))
    (hd : ∀ (b : B) (s : ℕ) (h : s + 1 < n),
      a ((b, ⟨s, by omega⟩), true) = ((b, ⟨s + 1, h⟩), false) ∧
      a ((b, ⟨s + 1, h⟩), false) = ((b, ⟨s, by omega⟩), true)) :
    ∀ f : B × Fin n → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : (B × Fin n) × Bool =>
        f p.1 ≠ f (a p).1).card := by
  classical
  intro f hf
  let C := univ.filter fun x : B × Fin (n - 1) =>
    f (x.1, low x.2) ≠ f (x.1, high x.2)
  let G : B × Bool → Bool := fun p => f (i p).1
  let E := univ.filter fun p : B × Bool => G p ≠ G (R p)
  let X := univ.filter fun p : (B × Fin n) × Bool => f p.1 ≠ f (a p).1
  let IM := (C ×ˢ (univ : Finset Bool)).image chainMark
  let EM := E.image i
  have hiinj : Function.Injective i := by
    intro p q hpq
    rw [hi p, hi q] at hpq
    obtain ⟨b, k⟩ := p
    obtain ⟨c, l⟩ := q
    cases k <;> cases l <;> simp at hpq ⊢
    all_goals exact hpq
  have hIMcard : IM.card = 2 * C.card := by
    change ((C ×ˢ (univ : Finset Bool)).image chainMark).card = 2 * C.card
    rw [card_image_of_injective _ chainMark_injective, card_product]
    simp [Nat.mul_comm]
  have hEMcard : EM.card = E.card := card_image_of_injective _ hiinj
  have hIMsub : IM ⊆ X := by
    intro p hp
    obtain ⟨⟨x, k⟩, hx, rfl⟩ := mem_image.mp hp
    have hxC := (mem_product.mp hx).1
    have hchange := (mem_filter.mp hxC).2
    obtain ⟨b, s⟩ := x
    have hs : s.val + 1 < n := by omega
    have hstep := hd b s.val hs
    cases k
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa [chainMark, low, high, hstep.1] using hchange
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa [chainMark, low, high, hstep.2] using hchange.symm
  have hEMsub : EM ⊆ X := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    have hchange := (mem_filter.mp hq).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simpa [G, ha] using hchange
  have hdisj : Disjoint IM EM := by
    rw [Finset.disjoint_left]
    intro p hpIM hpEM
    obtain ⟨⟨⟨b, s⟩, k⟩, _, hp⟩ := mem_image.mp hpIM
    obtain ⟨q, _, hq⟩ := mem_image.mp hpEM
    subst p
    rw [hi q] at hq
    obtain ⟨c, l⟩ := q
    cases k <;> cases l <;> simp [chainMark, low, high] at hq
    all_goals omega
  have hcount : 2 * C.card + E.card ≤ X.card := by
    rw [← hIMcard, ← hEMcard, ← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hIMsub hEMsub)
  change 4 ≤ X.card
  by_cases hC2 : 2 ≤ C.card
  · omega
  have hCle : C.card ≤ 1 := by omega
  have constant_of_no_change (b : B)
      (hs : ∀ s : Fin (n - 1),
        f (b, low s) = f (b, high s)) :
      ∀ k : Fin n, f (b, k) = f (b, ⟨0, by omega⟩) := by
    intro k
    have aux : ∀ m (hm : m < n),
        f (b, ⟨m, hm⟩) = f (b, ⟨0, by omega⟩) := by
      intro m
      induction m with
      | zero => intro; rfl
      | succ m ih =>
          intro hm
          let s : Fin (n - 1) := ⟨m, by omega⟩
          have he := hs s
          have hp := ih (by omega)
          simpa [s, low, high] using he.symm.trans hp
    exact aux k.val k.isLt
  by_cases hC0 : C.card = 0
  · have hCempty : C = ∅ := card_eq_zero.mp hC0
    have hstep (b : B) (s : Fin (n - 1)) :
        f (b, low s) = f (b, high s) := by
      by_contra hne
      have hm : (b, s) ∈ C := by simp [C, hne]
      simp [hCempty] at hm
    have hconst (b : B) := constant_of_no_change b (hstep b)
    let g : B → Bool := fun b => f (b, ⟨0, by omega⟩)
    have hg : PathSubtour.Nonconstant g := by
      obtain ⟨u, v, huv⟩ := hf
      have huv' := huv
      rw [hconst u.1 u.2, hconst v.1 v.2] at huv'
      exact ⟨u.1, v.1, by simpa [g] using huv'⟩
    have hG (p : B × Bool) : G p = g p.1 := by
      obtain ⟨b, k⟩ := p
      change f (i (b, k)).1 = g b
      rw [hi]
      cases k <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Prod.fst, g]
      exact hconst b _
    have hE : E = univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1 := by
      ext p
      simp only [E, mem_filter, mem_univ, true_and]
      rw [hG p, hG (R p)]
    have hE4 : 4 ≤ E.card := by rw [hE]; exact h4 g hg
    omega
  · have hC1 : C.card = 1 := by omega
    obtain ⟨x, hCx⟩ := card_eq_one.mp hC1
    obtain ⟨b, s⟩ := x
    have hs : f (b, low s) ≠ f (b, high s) := by
      have hm : (b, s) ∈ C := by simp [hCx]
      exact (mem_filter.mp hm).2
    have hu (t : Fin (n - 1))
        (ht : f (b, low t) ≠ f (b, high t)) : t = s := by
      have hm : (b, t) ∈ C := by simp [C, ht]
      rw [hCx] at hm
      simpa using hm
    have hend : f (b, ⟨0, by omega⟩) ≠ f (b, ⟨n - 1, by omega⟩) :=
      unique_change_endpoints hn (fun k => f (b, k)) s hs hu
    have hGtwin : G (b, false) ≠ G (b, true) := by
      simpa [G, hi] using hend
    have hGnon : PathSubtour.Nonconstant G :=
      ⟨(b, false), (b, true), hGtwin⟩
    let D := univ.filter fun b : B => G (b, false) ≠ G (b, true)
    have hDsub : D ⊆ C.image Prod.fst := by
      intro c hc
      have hdiff := (mem_filter.mp hc).2
      have hex : ∃ t : Fin (n - 1), (c, t) ∈ C := by
        by_contra hnone
        have hstep (t : Fin (n - 1)) :
            f (c, low t) = f (c, high t) := by
          by_contra hne
          apply hnone
          exact ⟨t, by simp [C, hne]⟩
        have hcst := constant_of_no_change c hstep
        apply hdiff
        change f (i (c, false)).1 = f (i (c, true)).1
        rw [hi, hi]
        simpa using (hcst ⟨n - 1, by omega⟩).symm
      obtain ⟨t, ht⟩ := hex
      exact mem_image.mpr ⟨(c, t), ht, rfl⟩
    have hDle : D.card ≤ 1 := by
      calc
        D.card ≤ (C.image Prod.fst).card := card_le_card hDsub
        _ ≤ C.card := card_image_le
        _ = 1 := hC1
    have hEne : E.Nonempty := by
      by_contra hempty
      have hEempty : E = ∅ := not_nonempty_iff_eq_empty.mp hempty
      have hGR (p : B × Bool) : G p = G (R p) := by
        by_contra hne
        have hm : p ∈ E := by simp [E, hne]
        simp [hEempty] at hm
      have htwo := triangle_cross R hR h4 G hGR hGnon
      change 2 ≤ D.card at htwo
      omega
    obtain ⟨p, hp⟩ := hEne
    have hpchange := (mem_filter.mp hp).2
    have hE2 : 2 ≤ E.card := by
      by_cases hnext : G (R p) ≠ G (R (R p))
      · have hRp : R p ∈ E := by simp [E, hnext]
        have hne : p ≠ R p := fun h => hR p (congrArg Prod.fst h)
        rw [← card_pair hne]
        apply card_le_card
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp
        · exact hRp
      · have heq : G (R p) = G (R (R p)) := Classical.not_not.mp hnext
        have hlast : G (R (R p)) ≠ G (R (R (R p))) := by
          rw [htri p]
          exact fun h => hpchange (h.symm.trans heq.symm)
        have hR2p : R (R p) ∈ E := by simp [E, hlast]
        have hne : p ≠ R (R p) := by
          intro h
          have hr := congrArg R h
          rw [htri p] at hr
          exact hR p (congrArg Prod.fst hr.symm)
        rw [← card_pair hne]
        apply card_le_card
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp
        · exact hR2p
    omega

#print axioms square_chain_cut

end RailBridge.Subdivision
