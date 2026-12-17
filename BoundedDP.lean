import TourDP
import AddressTree
import PortFilter

namespace TourDecomposition
open Finset TreeBalance TSPRealTours SelectedCutTours

/-- The part of the state bound that depends only on the exception limit. -/
def stateFactor (k : ℕ) : ℕ :=
  (2*k+2+1) * ((24*(2*k+1))^(2*k+2) * (2*k+2).factorial)^2 *
    (2*(2*k+2)+1)^(2*(2*k+2)+1)

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "Pools" => Finset V → Finset (Finset V × Finset V)

/-- Count child pairs before the compatibility test.
Include all incident arc choices at leaves. -/
noncomputable def trials (c : V → V → ℝ) (r : V) (A : Pools) : BinTree V → ℕ
  | .leaf _ => (Fintype.card V + 1)^2
  | .node l t => trials c r A l + trials c r A t +
      (table c r A l).card * (table c r A t).card

theorem trials_bound (c : V → V → ℝ) (r : V) (A : Pools) (M : ℕ)
    (hb : ∀ s, (table c r A s).card ≤ M) (t : BinTree V) (hd : t.DisjointSubtrees) :
    trials c r A t ≤ (2*t.leaves.card-1) * (max (Fintype.card V+1) M)^2 := by
  induction t with
  | leaf v =>
    simp only [trials,BinTree.leaves,card_singleton,Nat.mul_one]
    exact (Nat.pow_le_pow_left (le_max_left _ _) 2).trans (Nat.le_mul_of_pos_left _ (by decide))
  | node l t ihl iht =>
    obtain ⟨hs,hl,ht⟩ := hd
    have he : 2*(l.leaves ∪ t.leaves).card-1 =
        (2*l.leaves.card-1) + (2*t.leaves.card-1) + 1 := by
      rw [card_union_of_disjoint hs]
      have h₁ := card_pos.mpr l.leaves_nonempty
      have h₂ := card_pos.mpr t.leaves_nonempty
      omega
    rw [trials,BinTree.leaves,he,add_mul,add_mul,one_mul]
    refine Nat.add_le_add (Nat.add_le_add (ihl hl) (iht ht)) ?_
    rw [sq]
    exact Nat.mul_le_mul ((hb l).trans (le_max_right _ _)) ((hb t).trans (le_max_right _ _))

private theorem factor_eq (k n : ℕ) :
    (2*k+2+1) * ((2*n)^(8*2+1) * (24*(2*k+1))^(2*k+2) * (2*k+2).factorial)^2 *
      (2*(2*k+2)+1)^(2*(2*k+2)+1) = stateFactor k * (2*n)^34 := by
  unfold stateFactor
  rw [mul_assoc ((2*n)^(8*2+1)),mul_pow,← pow_mul]
  change (2*k+2+1) * ((2*n)^34 * _) * _ = _
  ac_rfl

theorem port_table_card (c : V → V → ℝ) (r : V) (s : BinTree V)
    (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V) (L k : ℕ) (z : Finset V → V)
    (hb : ∀ x, (namePairs a H D L (2*k) 2 x).card ≤ (2*k+2+1) *
      ((2*Fintype.card V)^(8*2+1) * (24*(2*k+1))^(2*k+2) * (2*k+2).factorial)^2) :
    (table c r (fun C => portFilter a H D L (2*k) 2 (z C)) s).card ≤
      stateFactor k * (2*Fintype.card V)^34 := by
  let A := fun C => portFilter a H D L (2*k) 2 (z C)
  have he : A s.leaves ⊆ namePairs a H D L (2*k) 2 (z s.leaves) :=
    portFilter_subset_namePairs _ _ _ _ _ _ _
  refine (table_card c r A s (2*k+2) (fun _ h => namePairs_width _ _ _ _ _ _ _ (he h))).trans ?_
  exact (Nat.mul_le_mul_right _ ((card_le_card he).trans (hb _))).trans (factor_eq k _).le

/-- A single tree and its endpoint tests work for all cost tables with the
specified clean exchanges. Each node uses at most `stateFactor k * (2*n)^34`
entries. Each minimum at the root is a global minimum. -/
theorem bounded_exact (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (B : Finset V → Finset V) {k : ℕ} (hk : ∀ P ∈ T.sides, (B P).card ≤ k) :
    let n := Fintype.card V
    let M := stateFactor k * (2*n)^34
    ∃ (L : ℕ) (a : V → ℕ) (D : ℕ → ℕ → Finset V) (t : BinTree V),
      n ≤ 2^L ∧ 2^L ≤ 2*n ∧ (∀ d j, (D d j).card ≤ 2*k) ∧
      t.DisjointSubtrees ∧ t.leaves = univ ∧
      ∀ z : Finset V → V, (∀ C, C.Nonempty → z C ∈ C) →
      let A := fun C => portFilter a (3*L) D L (2*k) 2 (z C)
      ∀ (c : V → V → ℝ) (r : V), (∀ u v, c u v = c v u) →
      (∀ P ∈ T.sides, ∀ u v x y, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
        u ∉ B P → v ∉ B P → x ∉ B P → y ∉ B P →
        u ≠ x → v ≠ y → c u x + c v y ≤ c u v + c x y) →
      (∀ s, (table c r A s).card ≤ M) ∧
      trials c r A t ≤ (2*n-1) * (max (n+1) M)^2 ∧
      (solutions c r A t).Nonempty ∧
      ∀ G ∈ solutions c r A t, (∀ J ∈ solutions c r A t, price c G ≤ price c J) →
        ∃ s, IsTour r s ∧ (arcs r s r).toFinset = G ∧
          ∀ s', IsTour r s' → pathCost c r s r ≤ pathCost c r s' r := by
  intro n M
  obtain ⟨L,hn,hl,a,D,hi,ha,hD,hb,hop⟩ := bounded_endpoints T hT hu B hk
  obtain ⟨v,_⟩ := T.leaves_nonempty
  obtain ⟨t,hd,ht,hp⟩ := prefix_tree a (3*L) hi ha ⟨v⟩
  refine ⟨L,a,D,t,hn,hl,hD,hd,ht,?_⟩
  intro z hz A c r hs hg
  have hM (s : BinTree V) : (table c r A s).card ≤ M :=
    port_table_card c r s a (3*L) D L k z hb
  refine ⟨hM,?_,?_⟩
  · simpa only [ht,card_univ] using trials_bound c r A M hM t hd
  obtain ⟨l,hl',ho,hpass⟩ := hop c r hs hg
  apply solutions_exact c r A t hd ht _ (name_endpoint a (3*L) D) hl' ho
  intro C hC
  obtain ⟨d,hd',hp'⟩ := hp C hC
  have hc := hp' (z C) (hz C (BinTree.nonempty_of_mem_subtrees hC))
  have h := ports_at_prefix a (3*L) D (z C) d hl'
  dsimp only at h
  rw [← hc] at h
  rw [h]
  exact prefix_pair_mem_portFilter a (3*L) D L (2*k) 2 (z C) r l hl' d (hpass _ d hd')

#print axioms trials_bound
#print axioms bounded_exact

end TourDecomposition
