import CircuitFactors.Contacts
import CircuitFactors.Lift
import ManyPairs.CoverMarks

/-!
# A common choice of switches on a circuit partition
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {P : Finset (Finset E)}

/-- Each row changes color on every circuit. Each contact has switch frequency two thirds. -/
theorem circuit_switches (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hc : ∀ A ∈ P, Circuit g A)
    (hd : (P : Set (Finset E)).PairwiseDisjoint id) (hu : P.biUnion id = univ) :
    ∃ q : ℕ, 0 < q ∧ ∃ B : Fin (3 * q) → Finset V,
      (∀ i A, A ∈ P → (B i ∩ vertices g A).Nonempty) ∧
      (∀ v, (∑ i, if v ∈ B i then 1 else 0 : ℕ) = 2 * q) ∧
      ∀ i, ∃ D : Finset E, EvenState g D ∧
        ∀ A ∈ P, ∀ v ∈ B i ∩ vertices g A, (D ∩ (A ∩ star g v)).card = 1 := by
  obtain ⟨h,hx,hs,hv⟩ := contacts_of_partition hg hl hc hd hu
  have h3 := contacts_three hg hl h6 hn hc hd hu hx hs
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨q,hq,B,he,hhit,hfreq⟩ := spanning_even_rows hx h3 ⟨⟨_,_,hx v⟩⟩
  refine ⟨q,hq,B,?_,fun w => (hfreq w).trans (Nat.mul_comm _ _),?_⟩
  · intro i A hA
    rw [← hs ⟨A,hA⟩]
    exact hhit i _
  · intro i
    apply circuit_lift hl hc hd hv
    intro A hA
    rw [← hs ⟨A,hA⟩]
    exact degree_even (he i) _

#print axioms circuit_switches

omit [Fintype E] in
/-- At a switch, either one of the two local pairs determines the other. -/
private theorem other_pair {A C D S : Finset E}
    (hA : A ⊆ S) (hC : C ⊆ S) (hd : Disjoint A C)
    (ha : A.card = 2) (hc : C.card = 2) (hs : S.card = 4)
    (hD : (D ∩ S).card = 2) (h : (D ∩ A).card = 1) :
    (D ∩ C).card = 1 := by
  have heq : A ∪ C = S :=
    eq_of_subset_of_card_le (union_subset hA hC) (by rw [card_union_of_disjoint hd,ha,hc,hs])
  rw [← heq,inter_union_distrib_left,card_union_of_disjoint
    (hd.mono inter_subset_right inter_subset_right)] at hD
  omega

/-- Balance a row and its complement. A prescribed separation occurs in both rows. -/
private theorem balance_marked_row {D : Finset E} {M : V → Finset E} {B : Finset V}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hg : Quartic g) (he : EvenState g D)
    (hm : ∀ v ∈ B, M v ⊆ star g v ∧ (M v).card = 2 ∧ (D ∩ M v).card = 1) :
    ∃ X : Finset E, EvenState g X ∧ (∀ v, (X ∩ star g v).card = 2) ∧
      ∀ v ∈ B, (X ∩ M v).card = 1 := by
  let R : Bool → Finset E := fun b => if b then D else univ \ D
  have hR : ∀ i, EvenState g (R i) := by
    rintro (_|_)
    · exact rest_even (quartic_even hg) he (subset_univ _)
    exact he
  obtain ⟨Y,hy,hcount,hodd,hbal⟩ := balance_unmarked
    (v := fun j : ↥B => j.val) (M := fun j => M j.val) hl
    (fun j => ⟨(hm _ j.property).1,(hm _ j.property).2.1⟩) Subtype.val_injective hR
  have hsum (S : Finset E) : (Y true ∩ S).card + (Y false ∩ S).card = S.card := by
    have heq : (∑ i, (Y i ∩ S).card) = S.card := by
      rw [sum_inter_counts,sum_congr rfl (fun e _ => hcount e)]
      have h1 (e : E) : (∑ i, if e ∈ R i then 1 else 0 : ℕ) = 1 := by
        rw [Fintype.sum_bool]
        by_cases h : e ∈ D <;> simp [R,h]
      simp only [h1, sum_const, smul_eq_mul, mul_one]
    rwa [Fintype.sum_bool] at heq
  have hpair (v : V) (hv : v ∈ B) (i : Bool) : (Y i ∩ M v).card = 1 := by
    obtain ⟨_,hs,hd⟩ := hm v hv
    have hr : ((univ \ D) ∩ M v).card = 1 := by
      rw [show (univ \ D) ∩ M v = M v \ D by ext; simp [and_comm]]
      have := card_sdiff_add_card_inter (M v) D
      rw [inter_comm,hd,hs] at this
      omega
    have ho := hodd ⟨v,hv⟩
    have hboth : Odd (Y true ∩ M v).card ∧ Odd (Y false ∩ M v).card := by
      simp only [R,Fintype.sum_bool, if_true, Bool.false_eq_true,if_false,hd,hr,
        odd_one] at ho
      split_ifs at ho <;> simp_all only [and_self] <;> omega
    have := hsum (M v)
    have hp := hboth.1.pos
    have hq := hboth.2.pos
    cases i <;> omega
  have hcover (v : V) (i : Bool) : 0 < (Y i ∩ star g v).card := by
    by_cases hv : v ∈ B
    · have := card_le_card (inter_subset_inter (Subset.refl (Y i)) (hm _ hv).1)
      rw [hpair _ hv i] at this
      exact this
    apply card_pos.mpr
    apply covered_of_balance (hbal v (by intro j he; exact hv (he ▸ j.property))) _ i
    rw [Fintype.sum_bool, hsum,hg.degree]
    decide
  refine ⟨Y false,hy _,?_,fun v hv => hpair v hv _⟩
  intro v
  have h := hsum (star g v)
  rw [hg.degree] at h
  obtain ⟨a,ha⟩ := degree_even (hy true) v
  obtain ⟨b,hb⟩ := degree_even (hy false) v
  have := hcover v true
  have := hcover v false
  omega

private theorem realize_switches {B : Finset V} {D : Finset E}
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ A ∈ P, Circuit g A) (hd : (P : Set (Finset E)).PairwiseDisjoint id)
    (hu : P.biUnion id = univ) (he : EvenState g D)
    (hD : ∀ A ∈ P, ∀ v ∈ B ∩ vertices g A, (D ∩ (A ∩ star g v)).card = 1) :
    ∃ X : Finset E, EvenState g X ∧ (∀ v, (X ∩ star g v).card = 2) ∧
      ∀ A ∈ P, ∀ v ∈ B ∩ vertices g A, (X ∩ (A ∩ star g v)).card = 1 := by
  obtain ⟨h,hx,hs,_⟩ := contacts_of_partition hg hl hc hd hu
  let M (v : V) := (h v).1.val ∩ star g v
  have hfirst (v : V) : v ∈ vertices g (h v).1.val := by
    rw [← hs,star_iff hx]
    exact .inl rfl
  have hsize (v : V) : (M v).card = 2 := (hc _ (h v).1.property).degree hl (hfirst v)
  obtain ⟨X,hX,hdeg,hM⟩ := balance_marked_row (B := B) (M := M) hl hg he
    (fun v hv => ⟨inter_subset_right,hsize v,hD _ (h v).1.property v
      (mem_inter.mpr ⟨hv,hfirst v⟩)⟩)
  refine ⟨X,hX,hdeg,?_⟩
  intro A hA v hv
  obtain ⟨hvB,hvA⟩ := mem_inter.mp hv
  by_cases ha : (h v).1.val = A
  · rw [← ha]
    exact hM v hvB
  apply other_pair (A := M v) inter_subset_right inter_subset_right _
    (hsize v) ((hc _ hA).degree hl hvA) (hg.degree v) (hdeg v) (hM v hvB)
  exact (hd (h v).1.property hA ha).mono inter_subset_left inter_subset_left

/-- All specified circuits use both colors in each row.
At each visit, at least two thirds of the rows use different colors. -/
theorem split_circuit_rows (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hc : ∀ A ∈ P, Circuit g A) (hd : (P : Set (Finset E)).PairwiseDisjoint id) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * q) → Finset E,
      (∀ i, EvenState g (X i)) ∧ (∀ i v, (X i ∩ star g v).card = 2) ∧
      (∀ i A, A ∈ P → ∃ v ∈ vertices g A, (X i ∩ (A ∩ star g v)).card = 1) ∧
      ∀ A ∈ P, ∀ v ∈ vertices g A,
        2 * q ≤ ∑ i, if (X i ∩ (A ∩ star g v)).card = 1 then 1 else 0 := by
  obtain ⟨Q,hPQ,hcQ,hdQ,hu⟩ := extend_circuits hg hc hd
  obtain ⟨q,hq,B,hB,hfreq,hD⟩ := circuit_switches hg hl h6 hn hcQ hdQ hu
  choose X he hx hs using fun i =>
    let ⟨_,hd',hs'⟩ := hD i
    realize_switches hg hl hcQ hdQ hu hd' hs'
  refine ⟨q,hq,X,he,hx,?_,?_⟩
  · intro i A hA
    obtain ⟨v,hv⟩ := hB i A (hPQ hA)
    exact ⟨v,(mem_inter.mp hv).2,hs i A (hPQ hA) v hv⟩
  intro A hA v hv
  rw [← hfreq v]
  refine sum_le_sum fun i _ => ?_
  by_cases hb : v ∈ B i
  · simp [hb,hs i A (hPQ hA) v (mem_inter.mpr ⟨hb,hv⟩)]
  simp [hb]

#print axioms split_circuit_rows

end
end RailBridge.Paired
