import OffsetPencil
import OffsetRank

/-!
# Choice of offsets by successive restriction of linear forms

One direction can change the offsets of two or more circuits.
The rank on the current subspace gives a sufficient count of legal scalars.
The recursive call uses the radical.
-/

namespace RailBridge.Chords
open Finset Module
variable {V I K : Type} [Fintype V] [Field K] [CharP K 2]
    {R : Equiv.Perm (V × Bool)} {tag : V × Bool → I}
    {p : V × Bool → K} {s : V → K} {a : I → K}

inductive Eliminates (tag : V × Bool → I) (s : V → K) :
    Submodule K (VisitPair V K) → Set (I → K) → Prop
  | stop {P L} (h : ∀ x ∈ P, markConst s x.1) (hne : L.Nonempty) :
      Eliminates tag s P L
  | step {P Q : Submodule K (VisitPair V K)} {L : Set (I → K)} (z : I → K)
      (hr : ∀ x, x ∈ Q ↔ x ∈ P ∧ ∀ y ∈ P, portForm tag s z x y = 0)
      (next : Eliminates tag s Q {a | ∃ S : Finset K,
        (finrank K P < finrank K Q + S.card ∨
         ((∀ x ∈ P, portForm tag s z x x = 0) ∧ finrank K P < finrank K Q + 2 * S.card)) ∧
        ∀ t ∈ S, a + t • z ∈ L}) :
      Eliminates tag s P L

variable {P : Submodule K (VisitPair V K)} {L : Set (I → K)}

theorem Eliminates.offsets (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (h : Eliminates tag s P L) (hle : P ≤ primitives R s) :
    ∃ a ∈ L, ∀ x ∈ P, (∀ y ∈ P, testForm tag p s a x y = 0) → markConst s x.1 := by
  induction h with
  | stop hf hne =>
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, fun x hx _ => hf x hx⟩
  | @step P Q L z hr _ ih =>
    obtain ⟨a, ⟨S, hs, hL⟩, ha⟩ := ih (fun x hx => hle ((hr x).mp hx).1)
    obtain ⟨t, ht', hg⟩ := choose_pencil P Q (testForm tag p s a) (portForm tag s z)
      (fun x => markConst s x.1) S hr (portForm_symm z)
      (fun _ hx _ hy => testForm_symm (hle hx) (hle hy))
      (fun _ hx hc _ hy => testForm_const ht hp (hle hx) (hle hy) hc) ha hs
    refine ⟨a + t • z, hL t ht', fun x hx he => hg x hx ?_⟩
    intro y hy
    rw [← testForm_change]
    exact he y hy

omit [CharP K 2] in
theorem Eliminates.forces (h : Eliminates tag s P L) (hle : P ≤ primitives R s)
    {x : VisitPair V K} (hx : x ∈ P)
    (hb : ∀ z, ∀ y ∈ primitives R s, portForm tag s z x y = 0) :
    markConst s x.1 := by
  induction h with
  | stop hf _ => exact hf _ hx
  | @step _ _ _ z hr _ ih =>
    exact ih (fun w hw => hle ((hr w).mp hw).1)
      ((hr x).mpr ⟨hx, fun y hy => hb z y (hle hy)⟩)

#print axioms Eliminates.offsets

variable {Q : Submodule K (VisitPair V K)} {L' : Set (I → K)}

omit [CharP K 2] in
theorem Eliminates.mono (h : Eliminates tag s P L) (hle : L ⊆ L') :
    Eliminates tag s P L' := by
  induction h generalizing L' with
  | stop hf hne => exact .stop hf (hne.mono hle)
  | step z hr _ ih =>
    refine .step z hr (ih ?_)
    rintro a ⟨S, hs, hS⟩
    exact ⟨S, hs, fun t ht => hle (hS t ht)⟩

/-- Use the number of nonzero changes across the two visits.
If all nonzero changes agree, two choices suffice for four affected vertices. -/
theorem Eliminates.by_marks (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (hle : P ≤ primitives R s) (z : I → K)
    (D : Finset V) (hd : ∀ v, v ∈ D ↔ jump tag s z v ≠ 0)
    (hr : ∀ x, x ∈ Q ↔ x ∈ P ∧ ∀ y ∈ P, portForm tag s z x y = 0)
    (next : Eliminates tag s Q {a | ∃ S : Finset K,
      (D.card - 2 < S.card ∨
        ((∃ r, ∀ v, jump tag s z v = 0 ∨ jump tag s z v = r) ∧ D.card - 2 < 2 * S.card)) ∧
      ∀ t ∈ S, a + t • z ∈ L}) :
    Eliminates tag s P L := by
  have hdim := portForm_rank ht hp hle z D hd hr
  refine .step z hr (next.mono ?_)
  rintro a ⟨S, hs, hS⟩
  refine ⟨S, ?_, hS⟩
  rcases hs with hs | ⟨⟨r, hw⟩, hs⟩
  · left; omega
  · exact Or.inr ⟨fun _ hx => portForm_alt ht z r hw (hle hx), by omega⟩

#print axioms Eliminates.by_marks

variable [DecidableEq I] [DecidableEq V]

omit [DecidableEq V] [CharP K 2] in
theorem Eliminates.connected (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (hn : ∀ i, (marks tag s i).Nonempty)
    (h : Eliminates tag s (primitives R s) L) (k : V → K)
    (hk : ∀ i, ∀ e ∈ marks tag s i, ∀ d ∈ marks tag s i, k e.1 = k d.1) :
    markConst s k := by
  choose r hr using hn
  let d := fun e => k (r (tag e)).1
  have hd (e : V × Bool) : d (R e) = d e := by simp [d, ht]
  have he (e : V × Bool) : s e.1 * k e.1 = s e.1 * d e := by
    by_cases hs : s e.1 = 0
    · rw [hs, zero_mul, zero_mul]
    rw [hk (tag e) e (mem_marks.mpr ⟨rfl, hs⟩) _ (hr _)]
  let x : VisitPair V K := (k, fun e => p e * d e)
  have hx : x ∈ primitives R s := by
    intro e
    dsimp only [x]
    rw [hd, ← sub_mul, hp, he]
  apply h.forces le_rfl hx
  intro z y hy
  have hconst (e : V × Bool) : z (tag (R e)) * d (R e) = z (tag e) * d e := by
    rw [hd, ht]
  rw [← port_sum_change hy (d := fun e => z (tag e) * d e) hconst]
  apply sum_congr rfl
  intro e _
  dsimp only [x]
  linear_combination (z (tag e) * y.1 e.1) * he e

open TSPRealTours FractionalCuts

theorem Eliminates.tours [Nontrivial V] [Fintype K] [Algebra (ZMod 2) K]
    (hk : Fintype.card K = 4) (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (hr : ByCircuit R tag) (hn : ∀ i, (marks tag s i).Nonempty)
    (h : Eliminates tag s (primitives R s) L)
    (hd : ∀ c ∈ L, ∀ v, s v = 0 → Label tag p c (v, false) ≠ Label tag p c (v, true))
    (o : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c o (l i) o) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        objective c (graphPoint 4 (edge R)) := by
  obtain ⟨a, ha, hgood⟩ := h.offsets ht hp le_rfl
  have he : ∀ f k, Fits R tag p a f k → ∀ u v, f u = f v ∧ k u = k v := by
    intro f k hf
    obtain ⟨x, hx, hxf, hy⟩ := hf.test_zero ht hp
    apply hf.constants ht hp hr (fun g hg => h.connected ht hp hn g hg) hn (hd a ha)
    rw [← hxf]
    exact hgood x hx fun y _ => hy y
  obtain ⟨q, hq, hx, hy⟩ := colors_of_steps hk (label_step ht hp a) he
  apply hq.pencil.independent.tours hq.connected _ (Binary.triple_flow hx hy) o
  intro g
  simp only [edge, sum_add_distrib]
  rw [Equiv.sum_comp R (fun e => g e.1), CharTwo.add_self_eq_zero]

#print axioms Eliminates.tours

end RailBridge.Chords
