import ChainLinks
import CliqueMoments

/-!
# Products of terminal-chain moments

This file combines two local moments with fixed chain links.
-/

namespace TerminalChains

open Finset LiteralLifting LiftedSubtour

variable {V : Type} [DecidableEq V]

noncomputable section

private def localSet (τ : V → V)
    (S : Finset ((Bool × V) × (Bool × V))) (z : Bool) : Finset (V × V) :=
  CliqueMoments.localPairs (S.filter (fun e => link τ e.1 ≠ e.2)) z

private def allowed (τ : V → V) (S : Finset ((Bool × V) × (Bool × V))) : Prop :=
  ∀ e ∈ S, e.2 = link τ e.1 ∨ e.1.1 = e.2.1

private noncomputable def chainMoment (τ : V → V) (m : Finset (V × V) → ℝ)
    (S : Finset ((Bool × V) × (Bool × V))) : ℝ := by
  classical
  exact if allowed τ S then m (localSet τ S false) * m (localSet τ S true) else 0

private theorem link_involutive {τ : V → V} (hτ : Function.Involutive τ) :
    Function.Involutive (link τ) := by
  intro ⟨z,u⟩
  simp only [link]
  by_cases hfix : τ u = u
  · simp [hfix]
  · have hback : τ (τ u) ≠ τ u := by
      rw [hτ u]
      exact Ne.symm hfix
    have hforward : u ≠ τ u := fun h => hfix h.symm
    simp [hfix,hback,hτ u,hforward]

private theorem link_ne_self (τ : V → V) (u : Bool × V) : link τ u ≠ u := by
  rcases u with ⟨z,u⟩
  by_cases hfix : τ u = u
  · cases z <;> simp [link,hfix]
  · simp [link,hfix]

private theorem localSet_card_le (τ : V → V)
    (S : Finset ((Bool × V) × (Bool × V))) (z : Bool) :
    (localSet τ S z).card ≤ S.card :=
  (CliqueMoments.localPairs_card_le _ _).trans (card_filter_le _ _)

private theorem localSet_insert_link (τ : V → V)
    (S : Finset ((Bool × V) × (Bool × V))) (u : Bool × V) (z : Bool) :
    localSet τ (insert (u,link τ u) S) z = localSet τ S z := by
  unfold localSet
  rw [filter_insert]
  simp

private theorem localSet_insert_same {τ : V → V}
    (S : Finset ((Bool × V) × (Bool × V))) {u v : Bool × V}
    (hnlink : link τ u ≠ v) (hsame : u.1 = v.1) :
    localSet τ (insert (u,v) S) u.1 = insert (u.2,v.2) (localSet τ S u.1) := by
  unfold localSet
  rw [filter_insert,if_pos hnlink]
  exact CliqueMoments.localPairs_insert_eq _ rfl hsame.symm

private theorem localSet_insert_other {τ : V → V}
    (S : Finset ((Bool × V) × (Bool × V))) {u v : Bool × V}
    (hnlink : link τ u ≠ v) {z : Bool} (hz : u.1 ≠ z ∨ v.1 ≠ z) :
    localSet τ (insert (u,v) S) z = localSet τ S z := by
  unfold localSet
  rw [filter_insert,if_pos hnlink]
  exact CliqueMoments.localPairs_insert_of_ne _ fun h =>
    hz.elim (fun hu => hu h.1) (fun hv => hv h.2)

private theorem chainMoment_empty {τ : V → V} {m : Finset (V × V) → ℝ}
    (hm : m ∅ = 1) : chainMoment τ m ∅ = 1 := by
  simp [chainMoment,allowed,localSet,hm]

private theorem chainMoment_insert_link {τ : V → V} {m : Finset (V × V) → ℝ}
    (S : Finset ((Bool × V) × (Bool × V))) (u : Bool × V) :
    chainMoment τ m (insert (u,link τ u) S) = chainMoment τ m S := by
  unfold chainMoment
  by_cases hS : allowed τ S
  · have hT : allowed τ (insert (u,link τ u) S) := by
      intro e he
      rcases mem_insert.mp he with rfl | he
      · exact Or.inl rfl
      · exact hS e he
    rw [if_pos hS,if_pos hT,localSet_insert_link,localSet_insert_link]
  · have hT : ¬ allowed τ (insert (u,link τ u) S) :=
      fun h => hS fun e he => h e (mem_insert_of_mem he)
    rw [if_neg hS,if_neg hT]

private theorem chainMoment_insert_forbidden {τ : V → V} {m : Finset (V × V) → ℝ}
    (S : Finset ((Bool × V) × (Bool × V))) {u v : Bool × V}
    (hnlink : link τ u ≠ v) (hcross : u.1 ≠ v.1) :
    chainMoment τ m (insert (u,v) S) = 0 := by
  rw [chainMoment,if_neg]
  intro h
  rcases h (u,v) (mem_insert_self _ _) with h | h
  · exact hnlink h.symm
  · exact hcross h

private theorem chainMoment_nonneg {τ : V → V} {m : Finset (V × V) → ℝ}
    {d : ℕ} (hm : ∀ S, S.card ≤ d + 1 → 0 ≤ m S)
    (S : Finset ((Bool × V) × (Bool × V))) (hS : S.card ≤ d + 1) :
    0 ≤ chainMoment τ m S := by
  unfold chainMoment
  split_ifs
  · exact mul_nonneg (hm _ ((localSet_card_le τ S false).trans hS))
      (hm _ ((localSet_card_le τ S true).trans hS))
  · exact le_rfl

private theorem chainMoment_insert_same {τ : V → V} {m : Finset (V × V) → ℝ}
    (S : Finset ((Bool × V) × (Bool × V))) {u v : Bool × V}
    (hS : allowed τ S) (hnlink : link τ u ≠ v) (hsame : u.1 = v.1) :
    chainMoment τ m (insert (u,v) S) =
      if u.1 then
        m (localSet τ S false) * m (insert (u.2,v.2) (localSet τ S true))
      else
        m (insert (u.2,v.2) (localSet τ S false)) * m (localSet τ S true) := by
  classical
  have hT : allowed τ (insert (u,v) S) := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact Or.inr hsame
    · exact hS e he
  rw [chainMoment,if_pos hT]
  rcases u with ⟨z,u⟩
  rcases v with ⟨w,v⟩
  simp only at hsame
  subst w
  cases z
  · simp only [Bool.false_eq_true,if_false]
    rw [localSet_insert_same S hnlink rfl,
      localSet_insert_other S hnlink (Or.inl Bool.false_ne_true)]
  · simp only [if_true]
    rw [localSet_insert_same S hnlink rfl,
      localSet_insert_other S hnlink (Or.inl (Ne.symm Bool.false_ne_true))]

private theorem local_insert_le [Fintype V] {m : Finset (V × V) → ℝ} {d : ℕ}
    (hnonneg : ∀ S, S.card ≤ d + 1 → 0 ≤ m S)
    (hrow : ∀ S, S.card ≤ d → ∀ u, ∑ v : V, m (insert (u,v) S) = m S)
    (S : Finset (V × V)) (hS : S.card ≤ d) (u v : V) :
    m (insert (u,v) S) ≤ m S := by
  rw [← hrow S hS u]
  exact single_le_sum (fun w _ => hnonneg _ (by
    exact (card_insert_le (u,w) S).trans (Nat.add_le_add_right hS 1))) (mem_univ v)

private theorem chainMoment_insert_le [Fintype V]
    {τ : V → V} {m : Finset (V × V) → ℝ} {d : ℕ}
    (hnonneg : ∀ S, S.card ≤ d + 1 → 0 ≤ m S)
    (hrow : ∀ S, S.card ≤ d → ∀ u, ∑ v : V, m (insert (u,v) S) = m S)
    (S : Finset ((Bool × V) × (Bool × V))) (hS : S.card ≤ d)
    (u v : Bool × V) :
    chainMoment τ m (insert (u,v) S) ≤ chainMoment τ m S := by
  by_cases hall : allowed τ S
  · by_cases hlink : link τ u = v
    · subst v
      rw [chainMoment_insert_link]
    · by_cases hsame : u.1 = v.1
      · rw [chainMoment_insert_same S hall hlink hsame]
        have hfalse : (localSet τ S false).card ≤ d :=
          (localSet_card_le τ S false).trans hS
        have htrue : (localSet τ S true).card ≤ d :=
          (localSet_card_le τ S true).trans hS
        have hnfalse : 0 ≤ m (localSet τ S false) :=
          hnonneg _ (hfalse.trans (Nat.le_add_right d 1))
        have hntrue : 0 ≤ m (localSet τ S true) :=
          hnonneg _ (htrue.trans (Nat.le_add_right d 1))
        rw [chainMoment,if_pos hall]
        cases u.1
        · exact mul_le_mul_of_nonneg_right
            (local_insert_le hnonneg hrow _ hfalse _ _) hntrue
        · exact mul_le_mul_of_nonneg_left
            (local_insert_le hnonneg hrow _ htrue _ _) hnfalse
      · rw [chainMoment_insert_forbidden S hlink hsame]
        exact chainMoment_nonneg hnonneg S (hS.trans (Nat.le_add_right d 1))
  · have hins : ¬ allowed τ (insert (u,v) S) :=
      fun h => hall fun e he => h e (mem_insert_of_mem he)
    simp [chainMoment,hall,hins]

private def localWeight (m : Finset (V × V) → ℝ)
    (S : Bool → Finset (V × V)) (z : Bool) (u v : V) : ℝ :=
  m (insert (u,v) (S z)) / m (S z)

private theorem localWeight_nonneg {m : Finset (V × V) → ℝ} {d : ℕ}
    (hnonneg : ∀ S, S.card ≤ d + 1 → 0 ≤ m S)
    {S : Bool → Finset (V × V)} (hcard : ∀ z, (S z).card ≤ d)
    (z : Bool) (u v : V) : 0 ≤ localWeight m S z u v :=
  div_nonneg (hnonneg _ ((card_insert_le (u,v) (S z)).trans
    (Nat.add_le_add_right (hcard z) 1)))
    (hnonneg _ ((hcard z).trans (Nat.le_add_right d 1)))

private theorem localWeight_le_one [Fintype V]
    {m : Finset (V × V) → ℝ} {d : ℕ}
    (hnonneg : ∀ S, S.card ≤ d + 1 → 0 ≤ m S)
    (hrow : ∀ S, S.card ≤ d → ∀ u, ∑ v : V, m (insert (u,v) S) = m S)
    {S : Bool → Finset (V × V)} (hcard : ∀ z, (S z).card ≤ d)
    (z : Bool) (u v : V) : localWeight m S z u v ≤ 1 := by
  exact div_le_one_of_le₀ (local_insert_le hnonneg hrow _ (hcard z) u v)
    (hnonneg _ ((hcard z).trans (Nat.le_add_right d 1)))

private theorem localWeight_row [Fintype V]
    {m : Finset (V × V) → ℝ} {d : ℕ}
    (hrow : ∀ S, S.card ≤ d → ∀ u, ∑ v : V, m (insert (u,v) S) = m S)
    {S : Bool → Finset (V × V)} (hcard : ∀ z, (S z).card ≤ d)
    (hpos : ∀ z, 0 < m (S z)) (z : Bool) (u : V) :
    ∑ v : V, localWeight m S z u v = 1 := by
  unfold localWeight
  rw [← sum_div,hrow (S z) (hcard z) u,div_self (hpos z).ne']

private theorem combined_feasible [Fintype V]
    {τ : V → V} {m : Finset (V × V) → ℝ} {d : ℕ}
    (hτ : Function.Involutive τ)
    (hnonneg : ∀ S, S.card ≤ d + 1 → 0 ≤ m S)
    (hrow : ∀ S, S.card ≤ d → ∀ u, ∑ v : V, m (insert (u,v) S) = m S)
    (hsymm : ∀ S, S.card ≤ d → ∀ u v,
      m (insert (u,v) S) = m (insert (v,u) S))
    (hdiag : ∀ S, S.card ≤ d → ∀ u, m (insert (u,u) S) = 0)
    (hτzero : ∀ S, S.card ≤ d → ∀ u, m (insert (u,τ u) S) = 0)
    (hsubtour : ∀ S : Bool → Finset (V × V), (∀ z, (S z).card ≤ d) →
      (∀ z, 0 < m (S z)) → ∀ f : (Bool × V) → Bool,
      (∃ a b, f a ≠ f b) →
      2 ≤ (1 / 2 : ℝ) * ∑ u : Bool × V,
        ∑ v ∈ univ.filter (fun v => f u ≠ f v),
          combined τ (fun z i j => m (insert (i,j) (S z)) / m (S z)) u v)
    (S : Bool → Finset (V × V)) (hcard : ∀ z, (S z).card ≤ d)
    (hpos : ∀ z, 0 < m (S z)) :
    feasible 1 (combined τ (localWeight m S)) where
  nonneg_q := by norm_num
  nonneg_x := by
    intro u v
    unfold combined
    exact add_nonneg (by split_ifs <;> norm_num)
      (by split_ifs; exact localWeight_nonneg hnonneg hcard _ _ _; exact le_rfl)
  le_q := by
    intro u v
    by_cases hlink : link τ u = v
    · subst v
      rcases u with ⟨z,u⟩
      by_cases hfix : τ u = u
      · simp [combined,link,hfix]
      · have hz : localWeight m S z u (τ u) = 0 := by
          rw [localWeight,hτzero (S z) (hcard z) u,zero_div]
        simp [combined,link,hfix,hz]
    · by_cases hsame : u.1 = v.1
      · simpa [combined,hlink,hsame] using
          localWeight_le_one hnonneg hrow hcard u.1 u.2 v.2
      · simp [combined,hlink,hsame]
  symm := by
    intro u v
    have hlink : link τ u = v ↔ link τ v = u := by
      constructor
      · intro h
        rw [← h,link_involutive hτ]
      · intro h
        rw [← h,link_involutive hτ]
    by_cases hsame : u.1 = v.1
    · rcases u with ⟨zu,u⟩
      rcases v with ⟨zv,v⟩
      simp only at hsame
      subst zv
      have hm := hsymm (S zu) (hcard zu) u v
      simp [combined,hlink,localWeight,hm]
    · simp [combined,hsame,Ne.symm hsame,hlink]
  diag := by
    intro u
    rw [combined]
    simp [link_ne_self,hdiag (S u.1) (hcard u.1) u.2,localWeight]
  row_sum := by
    intro u
    have hfixed : ∑ v : Bool × V, (if link τ u = v then (1 : ℝ) else 0) = 1 := by
      simp
    have hlocal : ∑ v : Bool × V,
        (if u.1 = v.1 then localWeight m S u.1 u.2 v.2 else 0) = 1 := by
      rw [Fintype.sum_prod_type]
      cases u.1 <;> simp [localWeight_row hrow hcard hpos]
    simp only [combined,sum_add_distrib,hfixed,hlocal]
    norm_num
  subtour := by simpa [localWeight] using hsubtour S hcard hpos

omit [DecidableEq V] in
private theorem feasible_scale [Fintype V] {q : ℝ} {x : V → V → ℝ}
    (hq : 0 ≤ q) (hx : feasible 1 x) : feasible q (fun u v => q * x u v) where
  nonneg_q := hq
  nonneg_x := fun u v => mul_nonneg hq (hx.nonneg_x u v)
  le_q := fun u v => by
    simpa using mul_le_mul_of_nonneg_left (hx.le_q u v) hq
  symm := fun u v => by rw [hx.symm]
  diag := fun u => by rw [hx.diag,mul_zero]
  row_sum := fun u => by rw [← mul_sum,hx.row_sum]; ring
  subtour := fun f hf => by
    have hbase : 2 ≤ (1 / 2 : ℝ) * ∑ i : V,
        ∑ j ∈ univ.filter (fun j => f i ≠ f j), x i j := by
      simpa using hx.subtour f hf
    have hsum : (∑ i : V, ∑ j ∈ univ.filter (fun j => f i ≠ f j), q * x i j) =
        q * ∑ i : V, ∑ j ∈ univ.filter (fun j => f i ≠ f j), x i j := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
    calc
      2 * q = q * 2 := mul_comm _ _
      _ ≤ q * ((1 / 2 : ℝ) * ∑ i : V,
          ∑ j ∈ univ.filter (fun j => f i ≠ f j), x i j) :=
        mul_le_mul_of_nonneg_left hbase hq
      _ = (1 / 2 : ℝ) * ∑ i : V,
          ∑ j ∈ univ.filter (fun j => f i ≠ f j), q * x i j := by
        rw [hsum]
        ring

private theorem chainMoment_insert_eq [Fintype V]
    {τ : V → V} {m : Finset (V × V) → ℝ} {d : ℕ}
    (hτzero : ∀ S, S.card ≤ d → ∀ u, m (insert (u,τ u) S) = 0)
    (S : Finset ((Bool × V) × (Bool × V))) (hS : S.card ≤ d)
    (hall : allowed τ S) (hpos : ∀ z, 0 < m (localSet τ S z))
    (u v : Bool × V) :
    chainMoment τ m (insert (u,v) S) = chainMoment τ m S *
      combined τ (localWeight m (localSet τ S)) u v := by
  by_cases hlink : link τ u = v
  · subst v
    rw [chainMoment_insert_link]
    have hcombined : combined τ (localWeight m (localSet τ S)) u (link τ u) = 1 := by
      rcases u with ⟨z,u⟩
      by_cases hfix : τ u = u
      · simp [combined,link,hfix]
      · have hzero : localWeight m (localSet τ S) z u (τ u) = 0 := by
          rw [localWeight,hτzero _ ((localSet_card_le τ S z).trans hS) u,zero_div]
        simp [combined,link,hfix,hzero]
    rw [hcombined,mul_one]
  · by_cases hsame : u.1 = v.1
    · rw [chainMoment_insert_same S hall hlink hsame,chainMoment,if_pos hall]
      rcases u with ⟨z,u⟩
      rcases v with ⟨w,v⟩
      simp only at hsame
      subst w
      cases z
      · simp only [Bool.false_eq_true,if_false]
        simp [combined,hlink,localWeight]
        field_simp [(hpos false).ne']
        ring
      · simp only [if_true]
        simp [combined,hlink,localWeight]
        field_simp [(hpos true).ne']
        ring
    · rw [chainMoment_insert_forbidden S hlink hsame]
      simp [combined,hlink,hsame]

private theorem positive_feasible [Fintype V]
    {τ : V → V} {m : Finset (V × V) → ℝ} {d : ℕ}
    (hτ : Function.Involutive τ)
    (hnonneg : ∀ S, S.card ≤ d + 1 → 0 ≤ m S)
    (hrow : ∀ S, S.card ≤ d → ∀ u, ∑ v : V, m (insert (u,v) S) = m S)
    (hsymm : ∀ S, S.card ≤ d → ∀ u v,
      m (insert (u,v) S) = m (insert (v,u) S))
    (hdiag : ∀ S, S.card ≤ d → ∀ u, m (insert (u,u) S) = 0)
    (hτzero : ∀ S, S.card ≤ d → ∀ u, m (insert (u,τ u) S) = 0)
    (hsubtour : ∀ S : Bool → Finset (V × V), (∀ z, (S z).card ≤ d) →
      (∀ z, 0 < m (S z)) → ∀ f : (Bool × V) → Bool,
      (∃ a b, f a ≠ f b) →
      2 ≤ (1 / 2 : ℝ) * ∑ u : Bool × V,
        ∑ v ∈ univ.filter (fun v => f u ≠ f v),
          combined τ (fun z i j => m (insert (i,j) (S z)) / m (S z)) u v)
    (S : Finset ((Bool × V) × (Bool × V))) (hS : S.card ≤ d) :
    feasible (chainMoment τ m S) (fun u v => chainMoment τ m (insert (u,v) S)) := by
  by_cases hq : chainMoment τ m S = 0
  · have hx : (fun u v => chainMoment τ m (insert (u,v) S)) = fun _ _ => 0 := by
      funext u v
      apply le_antisymm
      · have hle := chainMoment_insert_le (τ := τ) hnonneg hrow S hS u v
        rw [hq] at hle
        exact hle
      · exact chainMoment_nonneg hnonneg _ ((card_insert_le (u,v) S).trans
          (Nat.add_le_add_right hS 1))
    rw [hq,hx]
    exact feasible_zero
  · have hqpos : 0 < chainMoment τ m S :=
      lt_of_le_of_ne (chainMoment_nonneg hnonneg S
        (hS.trans (Nat.le_add_right d 1))) (Ne.symm hq)
    have hall : allowed τ S := by
      unfold chainMoment at hqpos
      split_ifs at hqpos with h
      · exact h
      · norm_num at hqpos
    have hcard : ∀ z, (localSet τ S z).card ≤ d :=
      fun z => (localSet_card_le τ S z).trans hS
    have hnfalse : 0 ≤ m (localSet τ S false) :=
      hnonneg _ ((hcard false).trans (Nat.le_add_right d 1))
    have hntrue : 0 ≤ m (localSet τ S true) :=
      hnonneg _ ((hcard true).trans (Nat.le_add_right d 1))
    have hprod : 0 < m (localSet τ S false) * m (localSet τ S true) := by
      simpa [chainMoment,hall] using hqpos
    have hlocalpos : ∀ z, 0 < m (localSet τ S z) := by
      intro z
      cases z <;> nlinarith
    have hc := combined_feasible hτ hnonneg hrow hsymm hdiag hτzero hsubtour
      (localSet τ S) hcard hlocalpos
    have hscaled := feasible_scale hqpos.le hc
    have hx : (fun u v => chainMoment τ m (insert (u,v) S)) =
        fun u v => chainMoment τ m S *
          combined τ (localWeight m (localSet τ S)) u v := by
      funext u v
      exact chainMoment_insert_eq hτzero S hS hall hlocalpos u v
    rw [hx]
    exact hscaled

private def localRowGroup [Fintype V] (τ : V → V)
    (e : (Bool × V) × (Bool × V)) : Finset ((Bool × V) × (Bool × V)) :=
  (univ.filter (fun j : V => link τ e.1 ≠ (e.1.1,j))).image
    (fun j => (e.1,(e.1.1,j)))

private theorem local_row_without_link [Fintype V]
    {τ : V → V} {m : Finset (V × V) → ℝ} {d : ℕ}
    (hrow : ∀ S, S.card ≤ d → ∀ u, ∑ v : V, m (insert (u,v) S) = m S)
    (hτzero : ∀ S, S.card ≤ d → ∀ u, m (insert (u,τ u) S) = 0)
    (T : Finset (V × V)) (hT : T.card ≤ d) (z : Bool) (u : V) :
    ∑ j ∈ univ.filter (fun j : V => link τ (z,u) ≠ (z,j)),
      m (insert (u,j) T) = m T := by
  by_cases hfix : τ u = u
  · simpa [link,hfix] using hrow T hT u
  · have hfilter : univ.filter (fun j : V => link τ (z,u) ≠ (z,j)) =
        univ.erase (τ u) := by
      ext j
      simp [link,hfix,ne_comm]
    rw [hfilter]
    have hsplit := add_sum_erase univ (fun j => m (insert (u,j) T)) (mem_univ (τ u))
    change m (insert (u,τ u) T) + ∑ j ∈ univ.erase (τ u), m (insert (u,j) T) =
      ∑ j : V, m (insert (u,j) T) at hsplit
    rw [hτzero T hT u,zero_add,hrow T hT u] at hsplit
    exact hsplit

private theorem chainMoment_local_row [Fintype V]
    {τ : V → V} {m : Finset (V × V) → ℝ} {d : ℕ}
    (hrow : ∀ S, S.card ≤ d → ∀ u, ∑ v : V, m (insert (u,v) S) = m S)
    (hτzero : ∀ S, S.card ≤ d → ∀ u, m (insert (u,τ u) S) = 0)
    (S : Finset ((Bool × V) × (Bool × V))) (hS : S.card ≤ d)
    (u : Bool × V) :
    ∑ j ∈ univ.filter (fun j : V => link τ u ≠ (u.1,j)),
      chainMoment τ m (insert (u,(u.1,j)) S) = chainMoment τ m S := by
  by_cases hall : allowed τ S
  · have hcard : ∀ z, (localSet τ S z).card ≤ d :=
      fun z => (localSet_card_le τ S z).trans hS
    rcases u with ⟨z,u⟩
    cases z
    · calc
        ∑ j ∈ univ.filter (fun j : V => link τ (false,u) ≠ (false,j)),
            chainMoment τ m (insert ((false,u),(false,j)) S)
            = ∑ j ∈ univ.filter (fun j : V => link τ (false,u) ≠ (false,j)),
                m (insert (u,j) (localSet τ S false)) * m (localSet τ S true) := by
              refine sum_congr rfl fun j hj => ?_
              rw [chainMoment_insert_same S hall (mem_filter.mp hj).2 rfl]
              simp
        _ = (∑ j ∈ univ.filter (fun j : V => link τ (false,u) ≠ (false,j)),
              m (insert (u,j) (localSet τ S false))) * m (localSet τ S true) := by
              rw [sum_mul]
        _ = m (localSet τ S false) * m (localSet τ S true) := by
              rw [local_row_without_link hrow hτzero _ (hcard false) false u]
        _ = chainMoment τ m S := by rw [chainMoment,if_pos hall]
    · calc
        ∑ j ∈ univ.filter (fun j : V => link τ (true,u) ≠ (true,j)),
            chainMoment τ m (insert ((true,u),(true,j)) S)
            = ∑ j ∈ univ.filter (fun j : V => link τ (true,u) ≠ (true,j)),
                m (localSet τ S false) * m (insert (u,j) (localSet τ S true)) := by
              refine sum_congr rfl fun j hj => ?_
              rw [chainMoment_insert_same S hall (mem_filter.mp hj).2 rfl]
              simp
        _ = m (localSet τ S false) *
              ∑ j ∈ univ.filter (fun j : V => link τ (true,u) ≠ (true,j)),
                m (insert (u,j) (localSet τ S true)) := by
              rw [mul_sum]
        _ = m (localSet τ S false) * m (localSet τ S true) := by
              rw [local_row_without_link hrow hτzero _ (hcard true) true u]
        _ = chainMoment τ m S := by rw [chainMoment,if_pos hall]
  · have hins : ∀ j : V, ¬ allowed τ (insert (u,(u.1,j)) S) :=
      fun j h => hall fun e he => h e (mem_insert_of_mem he)
    rw [chainMoment,if_neg hall]
    exact sum_eq_zero fun j _ => by simp [chainMoment,hins j]

private theorem chainMoment_group_row [Fintype V]
    {τ : V → V} {m : Finset (V × V) → ℝ} {d : ℕ}
    (hrow : ∀ S, S.card ≤ d → ∀ u, ∑ v : V, m (insert (u,v) S) = m S)
    (hτzero : ∀ S, S.card ≤ d → ∀ u, m (insert (u,τ u) S) = 0)
    (S : Finset ((Bool × V) × (Bool × V))) (hS : S.card ≤ d)
    (e : (Bool × V) × (Bool × V)) :
    ∑ f ∈ localRowGroup τ e, chainMoment τ m (insert f S) = chainMoment τ m S := by
  unfold localRowGroup
  rw [sum_image]
  · exact chainMoment_local_row hrow hτzero S hS e.1
  · intro i _ j _ h
    exact congrArg (fun f : (Bool × V) × (Bool × V) => f.2.2) h

/-- Two local moments and the fixed links give one signed TSP moment. -/
theorem exists_signed [Fintype V] {d : ℕ} {τ : V → V}
    {m : Finset (V × V) → ℝ}
    (hτ : Function.Involutive τ)
    (hnorm : m ∅ = 1)
    (hnonneg : ∀ S, S.card ≤ d + 1 → 0 ≤ m S)
    (hrow : ∀ S, S.card ≤ d → ∀ u, ∑ v : V, m (insert (u,v) S) = m S)
    (hsymm : ∀ S, S.card ≤ d → ∀ u v,
      m (insert (u,v) S) = m (insert (v,u) S))
    (hdiag : ∀ S, S.card ≤ d → ∀ u, m (insert (u,u) S) = 0)
    (hτzero : ∀ S, S.card ≤ d → ∀ u, m (insert (u,τ u) S) = 0)
    (hsubtour : ∀ S : Bool → Finset (V × V), (∀ z, (S z).card ≤ d) →
      (∀ z, 0 < m (S z)) → ∀ f : (Bool × V) → Bool,
      (∃ a b, f a ≠ f b) →
      2 ≤ (1 / 2 : ℝ) * ∑ u : Bool × V,
        ∑ v ∈ univ.filter (fun v => f u ≠ f v),
          combined τ (fun z i j => m (insert (i,j) (S z)) / m (S z)) u v) :
    ∃ M : Finset ((Bool × V) × (Bool × V)) → ℝ,
      LiftedSubtour.Signed d M ∧
      ∀ u v, M {(u,v)} = combined τ (fun _ i j => m {(i,j)}) u v := by
  let M := chainMoment τ m
  have hpositive : ∀ S : Finset ((Bool × V) × (Bool × V)), S.card ≤ d →
      feasible (M S) (fun u v => M (insert (u,v) S)) := by
    intro S hS
    exact positive_feasible hτ hnonneg hrow hsymm hdiag hτzero hsubtour S hS
  have hsigned : LiftedSubtour.Signed d M := by
    refine ⟨chainMoment_empty hnorm,?_⟩
    refine LiftedSubtour.feasible_eval M d (localRowGroup τ) ?_ hpositive
    intro e
    rcases e with ⟨u,v⟩
    by_cases hlink : link τ u = v
    · left
      subst v
      exact fun T _ => chainMoment_insert_link T u
    · by_cases hsame : u.1 = v.1
      · refine Or.inr (Or.inr ⟨?_,?_⟩)
        · unfold localRowGroup
          have hv : (u.1,v.2) = v := Prod.ext hsame rfl
          exact mem_image.mpr ⟨v.2,mem_filter.mpr ⟨mem_univ _,by simpa [hv] using hlink⟩,
            by rw [hv]⟩
        · exact fun T hT => chainMoment_group_row hrow hτzero T hT (u,v)
      · exact Or.inr (Or.inl fun T _ => chainMoment_insert_forbidden T hlink hsame)
  refine ⟨M,hsigned,?_⟩
  intro u v
  have hall : allowed τ (∅ : Finset ((Bool × V) × (Bool × V))) := by simp [allowed]
  have hlocalpos : ∀ z, 0 < m (localSet τ ∅ z) := by
    intro z
    simp [localSet,hnorm]
  have h := chainMoment_insert_eq hτzero
    (∅ : Finset ((Bool × V) × (Bool × V))) (by simp) hall hlocalpos u v
  have hlocal : localWeight m (localSet τ ∅) = fun _ i j => m {(i,j)} := by
    funext z i j
    rw [localWeight]
    simp [localSet,hnorm]
  rw [hlocal] at h
  simpa [M,chainMoment_empty hnorm] using h

#print axioms exists_signed

end

end TerminalChains
