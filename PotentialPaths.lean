import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

namespace PotentialPaths

section Walks

variable {V : Type*} {α : Type*}

/-- A directed walk in the graph of `adj`. -/
inductive Walk (adj : V → V → Prop) : V → V → Type _ where
  | nil (v : V) : Walk adj v v
  | cons {u v z : V} (h : adj u v) (p : Walk adj v z) : Walk adj u z

namespace Walk

variable {adj : V → V → Prop}

/-- The number of edges in a walk. -/
def length : ∀ {u v : V}, Walk adj u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

/-- The sum of edge weights along a walk. -/
def weight [AddMonoid α] (w : V → V → α) : ∀ {u v : V}, Walk adj u v → α
  | _, _, .nil _ => 0
  | u, _, .cons (v := v) _ p => w u v + p.weight w

/-- The list of vertices in a walk. -/
def support : ∀ {u v : V}, Walk adj u v → List V
  | _, _, .nil v => [v]
  | u, _, .cons _ p => u :: p.support

/-- Connect two walks that share an endpoint. -/
def append : ∀ {u v z : V}, Walk adj u v → Walk adj v z → Walk adj u z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

/-- Add one directed edge to the end of a walk. -/
def snoc {u v z : V} (p : Walk adj u v) (h : adj v z) : Walk adj u z :=
  p.append (.cons h (.nil z))

theorem support_length {u v : V} (p : Walk adj u v) :
    p.support.length = p.length + 1 := by
  induction p with
  | nil _ => rfl
  | cons _ p ih =>
    simp [support, length, ih]

theorem append_length {u v z : V} (p : Walk adj u v) (q : Walk adj v z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append, length]
  | cons _ p ih =>
    simp [append, length, ih, Nat.add_right_comm]

theorem append_weight [AddMonoid α] (w : V → V → α) {u v z : V}
    (p : Walk adj u v) (q : Walk adj v z) :
    (p.append q).weight w = p.weight w + q.weight w := by
  induction p with
  | nil _ => simp [append, weight]
  | cons _ p ih =>
    simp [append, weight, ih, add_assoc]

theorem snoc_length {u v z : V} (p : Walk adj u v) (h : adj v z) :
    (p.snoc h).length = p.length + 1 := by
  simp [snoc, append_length, length]

theorem snoc_weight [AddMonoid α] (w : V → V → α) {u v z : V}
    (p : Walk adj u v) (h : adj v z) :
    (p.snoc h).weight w = p.weight w + w v z := by
  simp [snoc, append_weight, weight]

/-- Divide a walk at a vertex in its support. -/
theorem split_at_mem [DecidableEq V] [AddMonoid α] (w : V → V → α) {u z x : V}
    (p : Walk adj u z) (hx : x ∈ p.support) :
    ∃ (p₁ : Walk adj u x) (p₂ : Walk adj x z),
      p₁.length + p₂.length = p.length ∧
      p₁.weight w + p₂.weight w = p.weight w := by
  induction p with
  | nil v =>
    simp only [support, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil x, .nil x, by simp [length], by simp [weight]⟩
  | @cons a b c h q ih =>
    simp only [support, List.mem_cons] at hx
    by_cases hxa : x = a
    · subst hxa
      exact ⟨.nil x, .cons h q, by simp [length], by simp [weight]⟩
    · have hxq : x ∈ q.support := hx.resolve_left hxa
      rcases ih hxq with ⟨q₁, q₂, hlen, hwt⟩
      refine ⟨.cons h q₁, q₂, ?_, ?_⟩
      · simp [length, ← hlen, Nat.add_right_comm]
      · simp [weight, ← hwt, add_assoc]

/-- A vertex that occurs two times determines a nonempty closed subwalk. -/
theorem extract_closed_subwalk [DecidableEq V] [AddMonoid α] (w : V → V → α) {u z : V}
    (p : Walk adj u z) (hdup : ¬ p.support.Nodup) :
    ∃ (x : V) (p₁ : Walk adj u x) (c : Walk adj x x) (p₂ : Walk adj x z),
      1 ≤ c.length ∧
      p₁.length + c.length + p₂.length = p.length ∧
      p₁.weight w + c.weight w + p₂.weight w = p.weight w := by
  induction p with
  | nil v =>
    exact False.elim (hdup (List.nodup_singleton v))
  | @cons a b d h q ih =>
    rw [support, List.nodup_cons] at hdup
    by_cases ha : a ∈ q.support
    · rcases split_at_mem w q ha with ⟨q₁, q₂, hlen, hwt⟩
      refine ⟨a, .nil a, .cons h q₁, q₂, ?_, ?_, ?_⟩
      · simp [length]
      · simp [length, ← hlen, Nat.add_right_comm]
      · simp [weight, ← hwt, add_assoc]
    · have hqdup : ¬ q.support.Nodup := fun hnd => hdup ⟨ha, hnd⟩
      rcases ih hqdup with ⟨x, q₁, c, q₂, hpos, hlen, hwt⟩
      refine ⟨x, .cons h q₁, c, q₂, hpos, ?_, ?_⟩
      · simp [length, ← hlen]
        omega
      · simp [weight, ← hwt, add_assoc]

end Walk

end Walks

section FoldMin

variable {V : Type*} [DecidableEq V]
variable {α : Type*} [LinearOrder α]

private theorem fold_min_le_init (s : Finset V) (b : α) (f : V → α) :
    Finset.fold min b f s ≤ b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans (min_le_right _ _) ih

private theorem fold_min_le_mem (s : Finset V) (b : α) (f : V → α) {u : V} (hu : u ∈ s) :
    Finset.fold min b f s ≤ f u := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_mem_empty u hu)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hu with rfl | hus
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hus)

private theorem le_fold_min (s : Finset V) (b : α) (f : V → α) {x : α}
    (hb : x ≤ b) (hf : ∀ u ∈ s, x ≤ f u) :
    x ≤ Finset.fold min b f s := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_min (hf a (Finset.mem_insert_self a s))
      (ih (fun u hu => hf u (Finset.mem_insert_of_mem hu)))

end FoldMin

section PotentialCore

variable {V : Type*}
variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- The potential `d` satisfies all difference constraints `d v ≤ d u + w u v`. -/
def IsPotential (adj : V → V → Prop) (w : V → V → α) (d : V → α) : Prop :=
  ∀ u v : V, adj u v → d v ≤ d u + w u v

/-- A feasible potential exists for `adj` and `w`. -/
def Feasible (adj : V → V → Prop) (w : V → V → α) : Prop :=
  ∃ d : V → α, IsPotential adj w d

/-- The potential difference between walk endpoints is at most the walk weight. -/
theorem potential_le_walk_weight {adj : V → V → Prop} {w : V → V → α} {d : V → α}
    (hpot : IsPotential adj w d) {u v : V} (p : Walk adj u v) :
    d v ≤ d u + p.weight w := by
  induction p with
  | nil v => simp [Walk.weight]
  | @cons a b c h q ih =>
    rw [Walk.weight]
    calc
      d c ≤ d b + q.weight w := ih
      _ ≤ (d a + w a b) + q.weight w := add_le_add_right (hpot a b h) _
      _ = d a + (w a b + q.weight w) := add_assoc _ _ _

/-- A feasible potential implies a nonnegative weight for each closed walk. -/
theorem closed_walk_weight_nonneg_of_feasible {adj : V → V → Prop} {w : V → V → α}
    (hfeas : Feasible adj w) {v : V} (c : Walk adj v v) :
    0 ≤ c.weight w := by
  rcases hfeas with ⟨d, hpot⟩
  have hle : d v + 0 ≤ d v + c.weight w := by
    simpa using potential_le_walk_weight hpot c
  exact le_of_add_le_add_left hle

end PotentialCore

section BellmanFord

variable {V : Type*} [Fintype V]
variable {α : Type*} [AddCommGroup α] [LinearOrder α]

/-- The finite set of vertices with an edge to `v`. -/
def inNeighbors (adj : V → V → Prop) [DecidableRel adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => adj u v)

/-- Update each vertex potential with the minimum of itself and all edge relaxations into it. -/
def bfStep (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    (d : V → α) (v : V) : α :=
  Finset.fold min (d v) (fun u => d u + w u v) (inNeighbors adj v)

/-- Synchronous Bellman-Ford steps from the zero potential. -/
def bfIter (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α) : ℕ → V → α
  | 0 => fun _ => 0
  | k + 1 => bfStep adj w (bfIter adj w k)

/-- Calculate the Bellman-Ford potential after `Fintype.card V - 1` rounds. -/
def bfPotential (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α) : V → α :=
  bfIter adj w (Fintype.card V - 1)

/-- One Bellman-Ford step decreases one or more vertex potentials. -/
def HasStrictImprovement (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    (d : V → α) : Prop :=
  ∃ v : V, bfStep adj w d v < d v

/-- A negative closed walk exists with length between `1` and `Fintype.card V`. -/
def HasNegativeClosedWalk (adj : V → V → Prop) (w : V → V → α) : Prop :=
  ∃ v : V, ∃ c : Walk adj v v, 1 ≤ c.length ∧ c.length ≤ Fintype.card V ∧ c.weight w < 0

instance instDecidableIsPotential (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) (d : V → α) : Decidable (IsPotential adj w d) := by
  unfold IsPotential
  infer_instance

instance instDecidableHasStrictImprovement (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) (d : V → α) : Decidable (HasStrictImprovement adj w d) := by
  unfold HasStrictImprovement
  infer_instance

/-- The result is `true` if `d` satisfies all difference constraints. -/
def isPotentialCheck (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    (d : V → α) : Bool :=
  decide (IsPotential adj w d)

/-- The result is `true` if one Bellman-Ford step decreases a vertex potential. -/
def strictImprovementCheck (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    (d : V → α) : Bool :=
  decide (HasStrictImprovement adj w d)

theorem isPotentialCheck_eq_true_iff (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) (d : V → α) :
    isPotentialCheck adj w d = true ↔ IsPotential adj w d := by
  simp [isPotentialCheck]

theorem strictImprovementCheck_eq_true_iff (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) (d : V → α) :
    strictImprovementCheck adj w d = true ↔ HasStrictImprovement adj w d := by
  simp [strictImprovementCheck]

theorem hasStrictImprovement_bfPotential_iff_card (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) :
    HasStrictImprovement adj w (bfPotential adj w) ↔
      ∃ v : V, bfIter adj w (Fintype.card V) v < bfIter adj w (Fintype.card V - 1) v := by
  constructor <;> rintro ⟨v, hv⟩
  · have hk : Fintype.card V - 1 + 1 = Fintype.card V :=
      Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨v⟩)
    refine ⟨v, ?_⟩
    rw [← hk]
    exact hv
  · have hk : Fintype.card V - 1 + 1 = Fintype.card V :=
      Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨v⟩)
    refine ⟨v, ?_⟩
    rw [← hk] at hv
    exact hv

section StepLemmas

variable [DecidableEq V]

/-- One Bellman-Ford step equals the `Finset.inf'` of its candidate values. -/
theorem bfStep_eq_inf' (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    (d : V → α) (v : V) :
    bfStep adj w d v =
      (insert (d v) ((inNeighbors adj v).image (fun u => d u + w u v))).inf'
        (Finset.insert_nonempty _ _) id := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | himg
    · exact fold_min_le_init _ _ _
    · rcases Finset.mem_image.mp himg with ⟨u, hu, rfl⟩
      exact fold_min_le_mem _ _ _ hu
  · apply le_fold_min
    · exact Finset.inf'_le id (Finset.mem_insert_self _ _)
    · intro u hu
      exact Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))

theorem bfStep_le_self (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    (d : V → α) (v : V) :
    bfStep adj w d v ≤ d v :=
  fold_min_le_init _ _ _

theorem bfStep_le_edge (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    (d : V → α) {u v : V} (h : adj u v) :
    bfStep adj w d v ≤ d u + w u v := by
  apply fold_min_le_mem
  simp [inNeighbors, h]

theorem le_bfStep (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    (d : V → α) {v : V} {x : α} (hv : x ≤ d v)
    (he : ∀ u, adj u v → x ≤ d u + w u v) :
    x ≤ bfStep adj w d v := by
  apply le_fold_min _ _ _ hv
  intro u hu
  simp only [inNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact he u hu

theorem bfStep_eq_self_or_exists_edge (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) (d : V → α) (v : V) :
    bfStep adj w d v = d v ∨ ∃ u : V, adj u v ∧ bfStep adj w d v = d u + w u v := by
  rw [bfStep_eq_inf']
  obtain ⟨y, hy, heq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.insert_nonempty (d v)
      ((inNeighbors adj v).image (fun u => d u + w u v))) id
  rw [heq]
  rcases Finset.mem_insert.mp hy with rfl | himg
  · exact Or.inl rfl
  · rcases Finset.mem_image.mp himg with ⟨u, hu, rfl⟩
    simp only [inNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Or.inr ⟨u, hu, rfl⟩

theorem isPotential_iff_no_strict_improvement (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) (d : V → α) :
    IsPotential adj w d ↔ ¬ HasStrictImprovement adj w d := by
  constructor
  · intro hpot ⟨v, hv⟩
    have hle : d v ≤ bfStep adj w d v :=
      le_bfStep adj w d le_rfl (fun u huv => hpot u v huv)
    exact not_lt_of_ge hle hv
  · intro hno u v huv
    have hge : d v ≤ bfStep adj w d v := by
      by_contra hlt
      exact hno ⟨v, lt_of_not_ge hlt⟩
    exact le_trans hge (bfStep_le_edge adj w d huv)

theorem bfIter_antitone (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    {m n : ℕ} (hmn : m ≤ n) (v : V) :
    bfIter adj w n v ≤ bfIter adj w m v := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm
    exact le_rfl
  | succ n ih =>
    rcases Nat.of_le_succ hmn with hle | rfl
    · exact le_trans (bfStep_le_self adj w (bfIter adj w n) v) (ih hle)
    · exact le_rfl

/-- Each value at step `k` equals the weight of a walk of length at most `k`. -/
theorem bfIter_exists_walk (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α) :
    ∀ (k : ℕ) (v : V),
      ∃ (u : V) (p : Walk adj u v), p.length ≤ k ∧ p.weight w = bfIter adj w k v
  | 0, v => ⟨v, .nil v, by simp [Walk.length], by simp [Walk.weight, bfIter]⟩
  | k + 1, v => by
    rcases bfStep_eq_self_or_exists_edge adj w (bfIter adj w k) v with hself | ⟨y, hy, hedge⟩
    · rcases bfIter_exists_walk adj w k v with ⟨u, p, hlen, hwt⟩
      exact ⟨u, p, Nat.le_succ_of_le hlen, hwt.trans hself.symm⟩
    · rcases bfIter_exists_walk adj w k y with ⟨u, p, hlen, hwt⟩
      refine ⟨u, p.snoc hy, ?_, ?_⟩
      · simp [Walk.snoc_length]
        exact hlen
      · simp [Walk.snoc_weight, hwt, hedge, bfIter]

end StepLemmas

section OrderedGroupTheorems

variable [DecidableEq V] [IsOrderedAddMonoid α]

/-- The value after `k + p.length` rounds is at most `bfIter adj w k u + p.weight w`. -/
theorem bfIter_add_length_le (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    {u v : V} (p : Walk adj u v) :
    ∀ k : ℕ, bfIter adj w (k + p.length) v ≤ bfIter adj w k u + p.weight w := by
  induction p with
  | nil v =>
    intro k
    simp [Walk.length, Walk.weight]
  | @cons a b c h q ih =>
    intro k
    have hstep : bfIter adj w (k + 1) b ≤ bfIter adj w k a + w a b :=
      bfStep_le_edge adj w (bfIter adj w k) h
    have hq : bfIter adj w ((k + 1) + q.length) c ≤ bfIter adj w (k + 1) b + q.weight w :=
      ih (k + 1)
    have hidx : k + (Walk.cons h q).length = (k + 1) + q.length := by
      simp [Walk.length]
      omega
    rw [hidx, Walk.weight]
    calc
      bfIter adj w ((k + 1) + q.length) c
          ≤ bfIter adj w (k + 1) b + q.weight w := hq
      _ ≤ (bfIter adj w k a + w a b) + q.weight w := add_le_add_right hstep _
      _ = bfIter adj w k a + (w a b + q.weight w) := add_assoc _ _ _

/-- The value at step `k` is at most the weight of each walk of length at most `k`. -/
theorem bfIter_le_walk_weight (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α)
    {k : ℕ} {u v : V} (p : Walk adj u v) (hlen : p.length ≤ k) :
    bfIter adj w k v ≤ p.weight w := by
  have h0 : bfIter adj w p.length v ≤ p.weight w := by
    simpa [bfIter] using bfIter_add_length_le adj w p 0
  exact le_trans (bfIter_antitone adj w hlen v) h0

/-- A strict improvement at step `k + 1` gives a witness walk of length `k + 1`. -/
theorem strict_improvement_exact_length (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) {k : ℕ} {v : V}
    (himp : bfIter adj w (k + 1) v < bfIter adj w k v) :
    ∃ (u : V) (p : Walk adj u v), p.length = k + 1 ∧ p.weight w = bfIter adj w (k + 1) v := by
  rcases bfIter_exists_walk adj w (k + 1) v with ⟨u, p, hlen, hwt⟩
  refine ⟨u, p, ?_, hwt⟩
  by_contra hne
  have hle : p.length ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hlen hne)
  have hbound : bfIter adj w k v ≤ bfIter adj w (k + 1) v := by
    rw [← hwt]
    exact bfIter_le_walk_weight adj w p hle
  exact not_lt_of_ge hbound himp

/-- If a vertex occurs two times in an improvement witness, a nonempty closed subwalk has negative weight. -/
theorem exact_length_nodup_or_negative_closed_subwalk (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) {k : ℕ} {u v : V} (p : Walk adj u v)
    (hlen : p.length = k + 1) (hwt : p.weight w = bfIter adj w (k + 1) v)
    (himp : bfIter adj w (k + 1) v < bfIter adj w k v) :
    p.support.Nodup ∨
      ∃ (x : V) (c : Walk adj x x), 1 ≤ c.length ∧ c.length ≤ k + 1 ∧ c.weight w < 0 := by
  by_cases hnd : p.support.Nodup
  · exact Or.inl hnd
  · right
    rcases Walk.extract_closed_subwalk w p hnd with ⟨x, p₁, c, p₂, hcpos, hsumlen, hsumwt⟩
    refine ⟨x, c, hcpos, ?_, ?_⟩
    · omega
    · let q : Walk adj u v := p₁.append p₂
      have hqlen : q.length ≤ k := by
        have : q.length = p₁.length + p₂.length := Walk.append_length p₁ p₂
        omega
      have hqbound : bfIter adj w k v ≤ q.weight w :=
        bfIter_le_walk_weight adj w q hqlen
      have hqwt : q.weight w = p₁.weight w + p₂.weight w := Walk.append_weight w p₁ p₂
      have hlt : q.weight w + c.weight w < q.weight w + 0 := by
        calc
          q.weight w + c.weight w
              = (p₁.weight w + p₂.weight w) + c.weight w := by rw [hqwt]
          _ = p₁.weight w + c.weight w + p₂.weight w := by rw [add_right_comm]
          _ = bfIter adj w (k + 1) v := hsumwt.trans hwt
          _ < bfIter adj w k v := himp
          _ ≤ q.weight w := hqbound
          _ = q.weight w + 0 := (add_zero _).symm
      exact lt_of_add_lt_add_left hlt

/-- A strict improvement after `Fintype.card V` rounds gives a negative closed walk of length at most `Fintype.card V`. -/
theorem strict_improvement_card_negative_closed_walk (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) {v : V}
    (himp : bfStep adj w (bfPotential adj w) v < bfPotential adj w v) :
    HasNegativeClosedWalk adj w := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let k := Fintype.card V - 1
  have hk : k + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  have himp' : bfIter adj w (k + 1) v < bfIter adj w k v := himp
  rcases strict_improvement_exact_length adj w himp' with ⟨u, p, hlen, hwt⟩
  rcases exact_length_nodup_or_negative_closed_subwalk adj w p hlen hwt himp' with hnd | hneg
  · exfalso
    have hcard : p.support.length ≤ Fintype.card V := hnd.length_le_card
    have hsup : p.support.length = Fintype.card V + 1 := by
      rw [Walk.support_length, hlen, hk]
    omega
  · rcases hneg with ⟨x, c, hcpos, hcle, hcwt⟩
    exact ⟨x, c, hcpos, hk ▸ hcle, hcwt⟩

/-- If `bfPotential` fails a constraint, a negative closed walk of length at most `Fintype.card V` exists. -/
theorem bfPotential_dichotomy (adj : V → V → Prop) [DecidableRel adj] (w : V → V → α) :
    IsPotential adj w (bfPotential adj w) ∨ HasNegativeClosedWalk adj w := by
  by_cases hpot : IsPotential adj w (bfPotential adj w)
  · exact Or.inl hpot
  · right
    have himp : HasStrictImprovement adj w (bfPotential adj w) := by
      by_contra hno
      exact hpot ((isPotential_iff_no_strict_improvement adj w (bfPotential adj w)).mpr hno)
    rcases himp with ⟨v, hv⟩
    exact strict_improvement_card_negative_closed_walk adj w hv

/-- Feasibility holds if and only if no negative closed walk of length at most `Fintype.card V` exists. -/
theorem feasible_iff_no_negative_closed_walk (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) :
    Feasible adj w ↔ ¬ HasNegativeClosedWalk adj w := by
  constructor
  · intro hfeas ⟨v, c, _, _, hneg⟩
    exact not_lt_of_ge (closed_walk_weight_nonneg_of_feasible hfeas c) hneg
  · intro hno
    rcases bfPotential_dichotomy adj w with hpot | hneg
    · exact ⟨bfPotential adj w, hpot⟩
    · exact False.elim (hno hneg)

/-- Feasibility holds if and only if `bfPotential` obeys all difference constraints. -/
theorem feasible_iff_isPotential_bfPotential (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) :
    Feasible adj w ↔ IsPotential adj w (bfPotential adj w) := by
  constructor
  · intro hfeas
    rcases bfPotential_dichotomy adj w with hpot | ⟨v, c, _, _, hneg⟩
    · exact hpot
    · exact False.elim (not_lt_of_ge (closed_walk_weight_nonneg_of_feasible hfeas c) hneg)
  · intro hpot
    exact ⟨bfPotential adj w, hpot⟩

/-- Feasibility holds if and only if no strict improvement occurs after `Fintype.card V` rounds. -/
theorem feasible_iff_no_strict_improvement (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) :
    Feasible adj w ↔ ¬ HasStrictImprovement adj w (bfPotential adj w) :=
  (feasible_iff_isPotential_bfPotential adj w).trans
    (isPotential_iff_no_strict_improvement adj w (bfPotential adj w))

/-- Feasibility holds if and only if no negative closed walk exists. -/
theorem feasible_iff_no_negative_closed_walk_any_length (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → α) :
    Feasible adj w ↔ ¬ ∃ v : V, ∃ c : Walk adj v v, c.weight w < 0 := by
  constructor
  · intro hfeas ⟨v, c, hneg⟩
    exact not_lt_of_ge (closed_walk_weight_nonneg_of_feasible hfeas c) hneg
  · intro hno
    refine (feasible_iff_no_negative_closed_walk adj w).mpr ?_
    rintro ⟨v, c, _, _, hneg⟩
    exact hno ⟨v, c, hneg⟩

end OrderedGroupTheorems

end BellmanFord

section RationalSpecialization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Constructive dichotomy for rational weights. -/
theorem bfPotential_dichotomy_rat (adj : V → V → Prop) [DecidableRel adj] (w : V → V → ℚ) :
    IsPotential adj w (bfPotential adj w) ∨ HasNegativeClosedWalk adj w :=
  bfPotential_dichotomy adj w

/-- Feasibility equivalence for rational weights. -/
theorem feasible_iff_no_negative_closed_walk_rat (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → ℚ) :
    Feasible adj w ↔ ¬ HasNegativeClosedWalk adj w :=
  feasible_iff_no_negative_closed_walk adj w

end RationalSpecialization

section Examples

/-- Directed 3-cycle relation on `Fin 3`. -/
def cycle3Adj (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

instance instDecidableCycle3Adj : DecidableRel cycle3Adj := by
  intro u v
  unfold cycle3Adj
  infer_instance

/-- Rational edge weights on `cycle3Adj` with cycle weight `1 / 4`. -/
def feasibleWeights (u v : Fin 3) : ℚ :=
  match u.val, v.val with
  | 0, 1 => (1 : ℚ) / 2
  | 1, 2 => (-1 : ℚ)
  | 2, 0 => (3 : ℚ) / 4
  | _, _ => 0

/-- Rational edge weights on `cycle3Adj` with cycle weight `-1 / 4`. -/
def negCycleWeights (u v : Fin 3) : ℚ :=
  match u.val, v.val with
  | 0, 1 => (1 : ℚ) / 2
  | 1, 2 => (-1 : ℚ)
  | 2, 0 => (1 : ℚ) / 4
  | _, _ => 0

private theorem inNeighbors_cycle3_0 : inNeighbors cycle3Adj 0 = {2} := by
  decide

private theorem inNeighbors_cycle3_1 : inNeighbors cycle3Adj 1 = {0} := by
  decide

private theorem inNeighbors_cycle3_2 : inNeighbors cycle3Adj 2 = {1} := by
  decide

private theorem bfStep_cycle3_0 (w : Fin 3 → Fin 3 → ℚ) (d : Fin 3 → ℚ) :
    bfStep cycle3Adj w d 0 = min (d 2 + w 2 0) (d 0) := by
  simp [bfStep, inNeighbors_cycle3_0]

private theorem bfStep_cycle3_1 (w : Fin 3 → Fin 3 → ℚ) (d : Fin 3 → ℚ) :
    bfStep cycle3Adj w d 1 = min (d 0 + w 0 1) (d 1) := by
  simp [bfStep, inNeighbors_cycle3_1]

private theorem bfStep_cycle3_2 (w : Fin 3 → Fin 3 → ℚ) (d : Fin 3 → ℚ) :
    bfStep cycle3Adj w d 2 = min (d 1 + w 1 2) (d 2) := by
  simp [bfStep, inNeighbors_cycle3_2]

theorem example_feasible_potential :
    bfPotential cycle3Adj feasibleWeights 0 = -(1 : ℚ) / 4 ∧
    bfPotential cycle3Adj feasibleWeights 1 = 0 ∧
    bfPotential cycle3Adj feasibleWeights 2 = -1 := by
  simp only [bfPotential, Fintype.card_fin, Nat.reduceSub, bfIter,
    bfStep_cycle3_0, bfStep_cycle3_1, bfStep_cycle3_2, feasibleWeights]
  norm_num

theorem example_feasible_check :
    isPotentialCheck cycle3Adj feasibleWeights (bfPotential cycle3Adj feasibleWeights) = true ∧
    strictImprovementCheck cycle3Adj feasibleWeights (bfPotential cycle3Adj feasibleWeights) =
      false := by
  rw [isPotentialCheck_eq_true_iff, Bool.eq_false_iff, ne_eq,
    strictImprovementCheck_eq_true_iff]
  have hpot : IsPotential cycle3Adj feasibleWeights (bfPotential cycle3Adj feasibleWeights) := by
    intro u v huv
    rcases example_feasible_potential with ⟨h0, h1, h2⟩
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h0, h1]; norm_num [feasibleWeights]
    · rw [h1, h2]; norm_num [feasibleWeights]
    · rw [h2, h0]; norm_num [feasibleWeights]
  exact ⟨hpot, (isPotential_iff_no_strict_improvement cycle3Adj feasibleWeights _).mp hpot⟩

theorem example_feasible_no_negative_cycle :
    Feasible cycle3Adj feasibleWeights ∧ ¬ HasNegativeClosedWalk cycle3Adj feasibleWeights := by
  have hpot : IsPotential cycle3Adj feasibleWeights (bfPotential cycle3Adj feasibleWeights) :=
    (isPotentialCheck_eq_true_iff _ _ _).mp example_feasible_check.1
  have hfeas : Feasible cycle3Adj feasibleWeights := ⟨bfPotential cycle3Adj feasibleWeights, hpot⟩
  exact ⟨hfeas, (feasible_iff_no_negative_closed_walk_rat cycle3Adj feasibleWeights).mp hfeas⟩

theorem example_negCycle_potential :
    bfPotential cycle3Adj negCycleWeights 0 = -(3 : ℚ) / 4 ∧
    bfPotential cycle3Adj negCycleWeights 1 = 0 ∧
    bfPotential cycle3Adj negCycleWeights 2 = -1 := by
  simp only [bfPotential, Fintype.card_fin, Nat.reduceSub, bfIter,
    bfStep_cycle3_0, bfStep_cycle3_1, bfStep_cycle3_2, negCycleWeights]
  norm_num

theorem example_negCycle_strict_check :
    isPotentialCheck cycle3Adj negCycleWeights (bfPotential cycle3Adj negCycleWeights) = false ∧
    strictImprovementCheck cycle3Adj negCycleWeights (bfPotential cycle3Adj negCycleWeights) =
      true := by
  rw [Bool.eq_false_iff, ne_eq, isPotentialCheck_eq_true_iff, strictImprovementCheck_eq_true_iff]
  have himp : HasStrictImprovement cycle3Adj negCycleWeights
      (bfPotential cycle3Adj negCycleWeights) := by
    refine ⟨1, ?_⟩
    rcases example_negCycle_potential with ⟨h0, h1, _⟩
    rw [bfStep_cycle3_1, h0, h1]
    norm_num [negCycleWeights]
  exact ⟨fun hpot =>
    (isPotential_iff_no_strict_improvement cycle3Adj negCycleWeights _).mp hpot himp, himp⟩

theorem example_negCycle_infeasible :
    ¬ Feasible cycle3Adj negCycleWeights ∧ HasNegativeClosedWalk cycle3Adj negCycleWeights := by
  have himp : HasStrictImprovement cycle3Adj negCycleWeights
      (bfPotential cycle3Adj negCycleWeights) :=
    (strictImprovementCheck_eq_true_iff _ _ _).mp example_negCycle_strict_check.2
  have hnotfeas : ¬ Feasible cycle3Adj negCycleWeights := by
    intro hfeas
    exact ((feasible_iff_no_strict_improvement cycle3Adj negCycleWeights).mp hfeas) himp
  rcases himp with ⟨v, hv⟩
  exact ⟨hnotfeas, strict_improvement_card_negative_closed_walk cycle3Adj negCycleWeights hv⟩

end Examples

end PotentialPaths

#print axioms PotentialPaths.bfPotential_dichotomy
#print axioms PotentialPaths.feasible_iff_no_negative_closed_walk
#print axioms PotentialPaths.feasible_iff_isPotential_bfPotential
#print axioms PotentialPaths.feasible_iff_no_strict_improvement
#print axioms PotentialPaths.feasible_iff_no_negative_closed_walk_any_length
#print axioms PotentialPaths.bfPotential_dichotomy_rat
#print axioms PotentialPaths.feasible_iff_no_negative_closed_walk_rat
#print axioms PotentialPaths.example_feasible_no_negative_cycle
#print axioms PotentialPaths.example_negCycle_infeasible
