import ForkInterior

/-!
# Three-row tests at a root

A price reply at the root is equivalent to four tests, one for each state `s`.
The test for `s = 0` uses one row in each split state.
The test for `s ≠ 0` uses one row in state zero and two rows in one split state `i ≠ s`.
A reply gives each test. If no reply exists, one test fails for all its rows.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

/-- The split state `i` is permitted in the test for the state `s`. -/
def allowedSplit (s i : Fin 4) : Prop := s = 0 ∨ (i ≠ 0 ∧ i ≠ s)

/-- The root states of the three rows of a test. -/
def testState (s i : Fin 4) : Fin 3 → Fin 4 :=
  if s = 0 then ![1,2,3] else ![0,i,i]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {w : E → ℝ} {C : V → (E → Bool) → ℝ}

/-- The cost of one row less the sum of all edge prices. -/
def rowExcess (w : E → ℝ) (C : V → (E → Bool) → ℝ) (x : E → Bool) (H : Finset E) : ℝ :=
  6 * (∑ d ∈ H, w d) + (∑ v, C v x) - ∑ d, w d

/-- Three rows with parity, connection away from the root and the root states of a test. -/
def testRows (g : E → V × V) (u : V) (r : Fin 4 → E) (s i : Fin 4)
    (x : Fin 3 → E → Bool) (H : Fin 3 → Finset E) : Prop :=
  allowedSplit s i ∧ (∀ j, Parity g (x j)) ∧
  (∀ j b, Away g u (color (x j) b ∪ H j)) ∧
  ∀ j, cutState (x j ∘ r) = testState s i j

/-- A price reply gives, for each state, a test with total excess at most zero. -/
theorem test_of_reply {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u)
    (h : PriceReply g u w C) (s : Fin 4) :
    ∃ i x H, testRows g u r s i x H ∧ (∑ j, rowExcess w C (x j) (H j)) ≤ 0 := by
  obtain ⟨P,hP,hrep⟩ := h
  obtain ⟨z,hz,hread⟩ := hP.read hr hi
  have hrow : ∀ k : Fin 4, ∃ (x : E → Bool) (H : Finset E), Parity g x ∧
      (∀ b, Away g u (color x b ∪ H)) ∧ cutState (x ∘ r) = k ∧ rowExcess w C x H ≤ z k := by
    intro k
    obtain ⟨y,hyr⟩ : ∃ y : E → Bool, ∀ i, y (r i) = pattern k i :=
      ⟨fun e => pattern k (Function.invFun r e),fun i =>
        congrArg (pattern k) (Function.leftInverse_invFun hr i)⟩
    have hy : Even (∑ e ∈ star g u, (y e).toNat) := by
      rw [← hi,sum_image hr.injOn]
      simp only [hyr]
      exact pattern_even k
    obtain ⟨x,H,hx,hxy,ha,hc⟩ := hrep y hy
    have hyk : y ∘ r = pattern k := funext hyr
    have hxk : x ∘ r = pattern k := funext fun i =>
      (hxy (r i) (by rw [← hi]; exact mem_image_of_mem r (mem_univ i))).trans (hyr i)
    have hp := hread y hy
    rw [hyk,pattern_state] at hp
    refine ⟨x,H,hx,ha,by rw [hxk,pattern_state],?_⟩
    rw [hp] at hc
    unfold rowExcess
    linarith
  choose X HH hpar haway hstate hcost using hrow
  have hfin : ∀ i, allowedSplit s i → (∑ j, z (testState s i j)) ≤ 0 →
      ∃ i x H, testRows g u r s i x H ∧ (∑ j, rowExcess w C (x j) (H j)) ≤ 0 := by
    intro i ha hz0
    have hsum : (∑ j, rowExcess w C (X (testState s i j)) (HH (testState s i j))) ≤
        ∑ j, z (testState s i j) := sum_le_sum fun j _ => hcost (testState s i j)
    exact ⟨i,fun j => X (testState s i j),fun j => HH (testState s i j),
      ⟨ha,fun j => hpar _,fun j b => haway _ b,fun j => hstate _⟩,hsum.trans hz0⟩
  have cand : ∀ s : Fin 4, s ≠ 0 →
      ∃ a b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ s ∧ b ≠ s := by decide
  by_cases hs : s = 0
  · refine hfin 0 (Or.inl hs) ?_
    rw [Fin.sum_univ_three,show testState s 0 = ![1,2,3] from if_pos hs]
    exact hz.1
  · obtain ⟨a,b,ha0,hb0,hab,has,hbs⟩ := cand s hs
    have hts : ∀ i, testState s i = ![0,i,i] := fun i => if_neg hs
    rcases hz.2 a b ha0 hb0 hab with h1 | h1
    · refine hfin a (Or.inr ⟨ha0,has⟩) ?_
      rw [Fin.sum_univ_three,hts]
      show z 0 + z a + z a ≤ 0
      linarith
    · refine hfin b (Or.inr ⟨hb0,hbs⟩) ?_
      rw [Fin.sum_univ_three,hts]
      show z 0 + z b + z b ≤ 0
      linarith

/-- If no price reply exists, one test has positive total excess for all its rows. -/
theorem test_of_failure (hg : Quartic g) (hC : ∀ v, StarPrice (star g v) (C v))
    {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u)
    (h : ¬ PriceReply g u w C) :
    ∃ s, ∀ i x H, testRows g u r s i x H → 0 < ∑ j, rowExcess w C (x j) (H j) := by
  by_contra hcon
  have htest : ∀ s, ∃ i x H, testRows g u r s i x H ∧
      (∑ j, rowExcess w C (x j) (H j)) ≤ 0 := by
    intro s
    by_contra hs
    exact hcon ⟨s,fun i x H ht => not_le.mp fun hle => hs ⟨i,x,H,ht,hle⟩⟩
  choose ti tx tH ht hle using htest
  have hT0 : ∀ i : Fin 4, testState 0 i = ![1,2,3] := fun i => if_pos rfl
  have hTn : ∀ s i : Fin 4, s ≠ 0 → testState s i = ![0,i,i] := fun s i hs => if_neg hs
  -- Each state has a cheapest row.
  have hmin : ∀ k : Fin 4, (∃ (x : E → Bool) (H : Finset E), Parity g x ∧
      cutState (x ∘ r) = k ∧ ∀ b, Away g u (color x b ∪ H)) →
      ∃ (x : E → Bool) (H : Finset E), Parity g x ∧ cutState (x ∘ r) = k ∧
        (∀ b, Away g u (color x b ∪ H)) ∧
        ∀ (y : E → Bool) (F : Finset E), Parity g y → cutState (y ∘ r) = k →
          (∀ b, Away g u (color y b ∪ F)) → rowExcess w C x H ≤ rowExcess w C y F := by
    classical
    rintro k ⟨x0,H0,h0⟩
    let rows := univ.filter fun t : (E → Bool) × Finset E =>
      Parity g t.1 ∧ cutState (t.1 ∘ r) = k ∧ ∀ b, Away g u (color t.1 b ∪ t.2)
    have hn : rows.Nonempty := ⟨(x0,H0),mem_filter.mpr ⟨mem_univ _,h0⟩⟩
    obtain ⟨⟨x,H⟩,hm,hmn⟩ := exists_min_image rows (fun t => rowExcess w C t.1 t.2) hn
    obtain ⟨hx,hs,hc⟩ := (mem_filter.mp hm).2
    exact ⟨x,H,hx,hs,hc,fun y F hy he hf => hmn (y,F)
      (mem_filter.mpr ⟨mem_univ _,hy,he,hf⟩)⟩
  have hex : ∀ k : Fin 4, ∃ (x : E → Bool) (H : Finset E), Parity g x ∧
      cutState (x ∘ r) = k ∧ ∀ b, Away g u (color x b ∪ H) := by
    have hpick : ∀ k : Fin 4, k ≠ 0 → ∃ j : Fin 3, (![1,2,3] : Fin 3 → Fin 4) j = k := by
      decide
    intro k
    by_cases hk : k = 0
    · exact ⟨tx 1 0,tH 1 0,(ht 1).2.1 0,
        ((ht 1).2.2.2 0).trans ((congrFun (hTn 1 (ti 1) (by decide)) 0).trans hk.symm),
        (ht 1).2.2.1 0⟩
    · obtain ⟨j,hj⟩ := hpick k hk
      exact ⟨tx 0 j,tH 0 j,(ht 0).2.1 j,
        ((ht 0).2.2.2 j).trans ((congrFun (hT0 (ti 0)) j).trans hj),(ht 0).2.2.1 j⟩
  choose X F hX hstate hAway hminr using fun k => hmin k (hex k)
  have hrowle : ∀ s j, rowExcess w C (X (testState s (ti s) j)) (F (testState s (ti s) j)) ≤
      rowExcess w C (tx s j) (tH s j) := fun s j =>
    hminr _ _ _ ((ht s).2.1 j) ((ht s).2.2.2 j) ((ht s).2.2.1 j)
  have hm : ∀ s, (∑ j, rowExcess w C (X (testState s (ti s) j))
      (F (testState s (ti s) j))) ≤ 0 := fun s =>
    (sum_le_sum fun j _ => hrowle s j).trans (hle s)
  -- The four cheapest rows give an admissible price.
  have hbound : PriceBound fun k => rowExcess w C (X k) (F k) := by
    have third : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
        ∃ s : Fin 4, s ≠ 0 ∧ ∀ t : Fin 4, t ≠ 0 → t ≠ s → t = i ∨ t = j := by decide
    unfold PriceBound
    refine ⟨?_,fun i j hi0 hj0 hij => ?_⟩
    · have h0 := hm 0
      rw [Fin.sum_univ_three,hT0] at h0
      exact h0
    · obtain ⟨s,hs0,hsel⟩ := third i j hi0 hj0 hij
      have hs := hm s
      rw [Fin.sum_univ_three,hTn s _ hs0] at hs
      have hs' : rowExcess w C (X 0) (F 0) + rowExcess w C (X (ti s)) (F (ti s)) +
          rowExcess w C (X (ti s)) (F (ti s)) ≤ 0 := hs
      rcases (ht s).1 with h0 | ⟨h1,h2⟩
      · exact absurd h0 hs0
      rcases hsel (ti s) h1 h2 with e | e
      · rw [e] at hs'
        left
        show rowExcess w C (X 0) (F 0) + 2 * rowExcess w C (X i) (F i) ≤ 0
        linarith
      · rw [e] at hs'
        right
        show rowExcess w C (X 0) (F 0) + 2 * rowExcess w C (X j) (F j) ≤ 0
        linarith
  -- The cheapest rows give a price reply.
  apply h
  refine ⟨fun y => rowExcess w C (X (cutState (y ∘ r))) (F (cutState (y ∘ r))),
    ⟨r,hr,hi,fun k => rowExcess w C (X k) (F k),hbound,fun _ => rfl⟩,?_⟩
  intro y hy
  obtain ⟨s,hs⟩ : ∃ s, s = cutState (y ∘ r) := ⟨_,rfl⟩
  have hXe : Even (∑ i, ((X s ∘ r) i).toNat) := by
    have hp := hX s u
    rw [← hi,sum_image hr.injOn] at hp
    exact hp
  have hy' : Even (∑ i, ((y ∘ r) i).toNat) := by
    rw [← hi,sum_image hr.injOn] at hy
    exact hy
  obtain ⟨b,hb⟩ := state_flip (X s ∘ r) (y ∘ r) hXe hy' ((hstate s).trans hs)
  have hCeq : ∀ v, C v (fun d => X s d ^^ b) = C v (X s) := by
    intro v
    obtain ⟨q,_,_,_,_,hq⟩ := hC v
    rw [hq,hq,show cutState ((fun d => X s d ^^ b) ∘ q) = cutState (X s ∘ q) from
      cutState_flip _ b]
  have hsum : (∑ v, C v fun d => X s d ^^ b) = ∑ v, C v (X s) :=
    sum_congr rfl fun v _ => hCeq v
  refine ⟨fun d => X s d ^^ b,F s,Parity.flip hg (hX s) b,?_,?_,?_⟩
  · intro d hd
    rw [← hi] at hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact hb i
  · intro k
    have heq : color (fun d => X s d ^^ b) k = color (X s) (k ^^ b) := by
      ext d
      simp only [color,mem_filter,mem_univ,true_and]
      cases b <;> cases k <;> cases X s d <;> decide
    rw [heq]
    exact hAway s _
  · show 6 * (∑ d ∈ F s, w d) + (∑ v, C v fun d => X s d ^^ b) ≤
      (∑ d, w d) + rowExcess w C (X (cutState (y ∘ r))) (F (cutState (y ∘ r)))
    rw [hsum,← hs]
    unfold rowExcess
    linarith

#print axioms test_of_reply
#print axioms test_of_failure

end
/-!
# The price gap after removal of a vertex

Remove a vertex and connect its four arms in two pairs.
The smaller graph has three rows that pass the root test at the joint prices.
If the initial graph fails the root test, the three lifted rows have a positive excess.
The excess contains only the state price at the removed vertex and its arm prices.
-/

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {w : E → ℝ} {C : V → (E → Bool) → ℝ}

/-- Each set of three rows for root test `s` has a positive total excess. -/
def blocked (g : E → V × V) (u : V) (r : Fin 4 → E) (w : E → ℝ)
    (C : V → (E → Bool) → ℝ) (s : Fin 4) : Prop :=
  ∀ i x H, testRows g u r s i x H → 0 < ∑ j, rowExcess w C (x j) (H j)

variable {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- The state price of a remaining vertex, read on the colors of the smaller graph. -/
def carry (g : E → V × V) (v : V) (p : Fin 4 → E) (C : V → (E → Bool) → ℝ)
    (t : Rest v) (x : Smaller g v → Bool) : ℝ :=
  C t.val (x ∘ collapse g v p)

/-- Three rows of the smaller graph pass root test `s` at the joint prices. -/
def smallTest (g : E → V × V) {v : V} (p : Fin 4 → E) (a : Fin 4 → Rest v)
    (u : Rest v) (r : Fin 4 → E) (w : E → ℝ) (C : V → (E → Bool) → ℝ) (s : Fin 4)
    (i : Fin 4) (x : Fin 3 → Smaller g v → Bool) (H : Fin 3 → Finset (Smaller g v)) : Prop :=
  testRows (smooth g a) u (collapse g v p ∘ r) s i x H ∧
    (∑ j, rowExcess (jointCost g a u w p) (carry g v p C) (x j) (H j)) ≤ 0

/-- The ordinary induction hypothesis applies after every pairing. -/
theorem Arms.smaller_prices (h : Arms g v p a) {n : ℕ} (ih : AtomicPrices n)
    (h4 : 4 ≤ Fintype.card V) (hn : Fintype.card V ≤ n + 1)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (u : Rest v) : RootedPrices (smooth g a) u := by
  have hcard : Fintype.card (Rest v) = Fintype.card V - 1 := by simp [Rest]
  haveI : Nontrivial (Rest v) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact prices_of_atoms ih (by omega : Fintype.card (Rest v) ≤ n) (h.quartic hl hg h6) u

omit [Fintype V] in
/-- The smaller graph inherits both the root order and the admissible prices. -/
theorem Arms.test_data (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (u : Rest v) {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u.val)
    (hC : ∀ t, StarPrice (star g t) (C t)) (hu : C u.val = fun _ => 0) :
    Function.Injective (collapse g v p ∘ r) ∧
    univ.image (collapse g v p ∘ r) = star (smooth g a) u ∧
    (∀ t, StarPrice (star (smooth g a) t) (carry g v p C t)) ∧
    carry g v p C u = fun _ => 0 := by
  have hm (k : Fin 4) : r k ∈ star g u.val := by
    rw [← hi]
    exact mem_image_of_mem r (mem_univ k)
  refine ⟨fun i j hij => hr (h.local_inj hl u (hm i) (hm j) hij),?_,?_,
    funext fun x => congrFun hu (x ∘ collapse g v p)⟩
  · rw [← h.local_image hl, ← hi, image_image]
  intro t
  rw [← h.local_image hl]
  exact (hC t.val).transport (h.local_inj hl t)

/-- The smaller graph passes each root test at the joint prices. -/
theorem Arms.small_exists (h : Arms g v p a) {n : ℕ} (ih : AtomicPrices n)
    (h4 : 4 ≤ Fintype.card V) (hn : Fintype.card V ≤ n + 1)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (u : Rest v) {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u.val)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ t, StarPrice (star g t) (C t)) (hu : C u.val = fun _ => 0)
    (s : Fin 4) : ∃ i x H, smallTest g p a u r w C s i x H := by
  obtain ⟨hj,hI,hc,hcu⟩ := h.test_data hl u hr hi hC hu
  exact test_of_reply hj hI
    (h.smaller_prices ih h4 hn hg hl h6 u _ (joint_nonneg a u p hw) _ hc hcu) s

/-- The two edges have the same color. That color and edges of price below `t`
connect their interior ends after deletion of the root. -/
def SameColorConnected (g : E → V × V) {v : V} (p : Fin 4 → E) (a : Fin 4 → Rest v)
    (u : Rest v) (w : E → ℝ) (t : ℝ) (x : Smaller g v → Bool) : Prop :=
  x (.inl false) = x (.inl true) ∧
  LinkedBelow (smooth g a) u (a 1) (a 2) x (x (.inl false)) (jointCost g a u w p) t

open scoped Classical in
/-- If the new edges differ in color or their inner ends lack a connection,
the lifted row costs at most the price `d` less the savings on the arms. -/
theorem Arms.charge_row (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0) {x : Smaller g v → Bool} {H : Finset (Smaller g v)}
    (hc : ∀ b, Away (smooth g a) u (color x b ∪ H)) (hx : Parity (smooth g a) x)
    (w : E → ℝ) (hw : ∀ d, 0 ≤ w d) {C : V → (E → Bool) → ℝ} {z : Fin 4 → ℝ}
    (hz : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = z (cutState (y ∘ p)))
    (t d : ℝ) (hd : z 1 ≤ d) (ht : z 0 + 6 * leastArm a u (w ∘ p) ≤ d + 6 * t) :
    ∃ K : Finset E, (∀ b, Away g u.val (color (x ∘ collapse g v p) b ∪ K)) ∧
    rowExcess w C (x ∘ collapse g v p) K ≤
      rowExcess (jointCost g a u w p) (carry g v p C) x H +
        ((if SameColorConnected g p a u w t x then z 0 + 6 * leastArm a u (w ∘ p) else d) -
          spare a u (w ∘ p)) := by
  obtain ⟨R, hR, hcost⟩ := h.jointRow hl u hu hc w hw
  have e1 : ∑ s, C s (x ∘ collapse g v p) =
      ∑ s : Rest v, carry g v p C s x + C v (x ∘ collapse g v p) :=
    RailBridge.Paired.rest_sum v _
  have e2 := hz (x ∘ collapse g v p) (h.parity hl hx v)
  rw [h.state x] at e2
  by_cases heq : x (.inl false) = x (.inl true)
  · rw [if_pos heq] at e2 hcost
    by_cases hlink : LinkedBelow (smooth g a) u (a 1) (a 2) x (x (.inl false))
        (jointCost g a u w p) t
    · have hp : SameColorConnected g p a u w t x := And.intro heq hlink
      refine ⟨reopen p H R, hR, ?_⟩
      rw [if_pos hp]
      unfold rowExcess
      linarith
    · have hp : ¬ SameColorConnected g p a u w t x := fun q => hlink (And.right q)
      obtain ⟨K, hK, hKw⟩ := h.refund u hu hc hR w t heq hlink
      refine ⟨K, hK, ?_⟩
      rw [if_neg hp]
      unfold rowExcess
      linarith
  · rw [if_neg heq] at e2 hcost
    have hp : ¬ SameColorConnected g p a u w t x := fun q => heq (And.left q)
    refine ⟨reopen p H R, hR, ?_⟩
    rw [if_neg hp]
    unfold rowExcess
    linarith

#print axioms Arms.charge_row

open scoped Classical
/-- All test triples of the smaller graph have positive total excess after the charge.
The triples need no upper bound on their initial cost. -/
theorem Arms.test_gap (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0) {r : Fin 4 → E} {s : Fin 4}
    (hb : blocked g u.val r w C s) (hw : ∀ d, 0 ≤ w d) {z : Fin 4 → ℝ}
    (hz : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = z (cutState (y ∘ p)))
    {i x H} (ht : testRows (smooth g a) u (collapse g v p ∘ r) s i x H) :
    ∀ t d : ℝ, z 1 ≤ d → z 0 + 6 * leastArm a u (w ∘ p) ≤ d + 6 * t →
      0 < ∑ j, (rowExcess (jointCost g a u w p) (carry g v p C) (x j) (H j) +
        ((if SameColorConnected g p a u w t (x j) then z 0 + 6 * leastArm a u (w ∘ p) else d) -
          spare a u (w ∘ p))) := by
  intro t d hd hth
  obtain ⟨hallow, hP, hA, hstate⟩ := ht
  choose K hK hcost using fun j : Fin 3 =>
    h.charge_row hl u hu (hA j) (hP j) w hw hz t d hd hth
  have hbig := hb i (fun j => x j ∘ collapse g v p) K
    ⟨hallow, fun j => h.parity hl (hP j), hK, hstate⟩
  exact hbig.trans_le (sum_le_sum fun j _ => hcost j)

/-- A blocked root test gives a positive price gap for each passing test of the smaller graph. -/
theorem Arms.small_gap (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0) {r : Fin 4 → E} {s : Fin 4}
    (hb : blocked g u.val r w C s) (hw : ∀ d, 0 ≤ w d) {z : Fin 4 → ℝ}
    (hz : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = z (cutState (y ∘ p)))
    {i x H} (ht : smallTest g p a u r w C s i x H) :
    ∀ t d : ℝ, z 1 ≤ d → z 0 + 6 * leastArm a u (w ∘ p) ≤ d + 6 * t →
      0 < ∑ j, ((if SameColorConnected g p a u w t (x j) then z 0 + 6 * leastArm a u (w ∘ p) else d) -
        spare a u (w ∘ p)) := by
  intro t d hd hth
  have hp := h.test_gap hl u hu hb hw hz ht.1 t d hd hth
  rw [sum_add_distrib] at hp
  linarith only [hp,ht.2]

#print axioms Arms.small_gap

/-- The smaller graph must fail the comparison test throughout the interval
from `A / 2` to `B`. Outside this interval the same formula gives a lower bound.
Only a color agreement with a cheap connection needs the high charge. -/
theorem Arms.refund_gap (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0) {r : Fin 4 → E} {s : Fin 4}
    (hb : blocked g u.val r w C s) (hw : ∀ d, 0 ≤ w d) {z : Fin 4 → ℝ}
    (hz : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = z (cutState (y ∘ p)))
    {i x H} (ht : testRows (smooth g a) u (collapse g v p ∘ r) s i x H) (l : ℝ) :
    let A := z 0 + 6 * leastArm a u (w ∘ p) - spare a u (w ∘ p)
    let B := spare a u (w ∘ p) - z 1
    let m := min (2*l - A) (B - l)
    3*m < ∑ j, (rowExcess (jointCost g a u w p) (carry g v p C) (x j) (H j) +
      if SameColorConnected g p a u w ((A + m + l)/6) (x j) then 2*l else -l) := by
  intro A B m
  let L := spare a u (w ∘ p)
  have h₁ : m ≤ 2*l - A := min_le_left _ _
  have h₂ : m ≤ B - l := min_le_right _ _
  have hp := h.test_gap hl u hu hb hw hz ht ((A + m + l)/6) (L - m - l)
    (by unfold B at h₂; unfold L; linarith) (by unfold A L; linarith)
  rw [← sub_pos,show 3*m = ∑ _ : Fin 3, m by simp,← sum_sub_distrib]
  refine hp.trans_le (sum_le_sum fun k _ => ?_)
  split
  · unfold A at h₁
    linarith
  · unfold L
    linarith

/-- The same lower bound holds with a charge for equal colors alone. -/
theorem Arms.scalar_gap (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0) {r : Fin 4 → E} {s : Fin 4}
    (hb : blocked g u.val r w C s) (hw : ∀ d, 0 ≤ w d) {z : Fin 4 → ℝ}
    (hz : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = z (cutState (y ∘ p)))
    {i x H} (ht : testRows (smooth g a) u (collapse g v p ∘ r) s i x H)
    (l : ℝ) (hl0 : 0 ≤ l) :
    let A := z 0 + 6 * leastArm a u (w ∘ p) - spare a u (w ∘ p)
    let B := spare a u (w ∘ p) - z 1
    3 * min (2*l - A) (B - l) <
      ∑ j, (rowExcess (jointCost g a u w p) (carry g v p C) (x j) (H j) +
        l * (2 - 3 * diff (x j (.inl false)) (x j (.inl true)))) := by
  refine (h.refund_gap hl u hu hb hw hz ht l).trans_le (sum_le_sum fun j _ => ?_)
  apply add_le_add_left
  split
  · next hh => rw [diff,if_pos hh.1]; linarith
  · unfold diff
    split <;> linarith

#print axioms Arms.refund_gap
#print axioms Arms.scalar_gap
end
end RailBridge.Paired
