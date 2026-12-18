import ListPrice
import ShortOrders

/-!
# Tours from a matched zero-price relation

Each permitted relation shape gives a Hamiltonian order with at most one
unit-price edge.
-/

namespace HalfCuts

open Finset FractionalCuts TSPRealTours CutObjectives

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- A connected matched relation on at most five pairs gives a subtour point of cost at most one. -/
theorem matched_tour (hn : 3 ≤ Fintype.card V)
    (hv : Fintype.card V = 2 * Fintype.card I)
    (p n : I → V) (hp : Function.Injective p) (hnn : Function.Injective n)
    (hpn : ∀ i j, p i ≠ n j)
    (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (R : I → I → Prop) (hr : ∀ i, R i i)
    (hR : ∀ i j, R i j → f (n i) (p j) = 0)
    (hPN : ∀ i j, f (p i) (n j) ≤ 1)
    (hPP : ∀ i j a, R a i → R a j → f (p i) (p j) ≤ 1)
    (hNN : ∀ i j a, R i a → R j a → f (n i) (n j) = 0)
    (hmin : 2 ≤ Fintype.card I) (hmax : Fintype.card I ≤ 5)
    (hstrong : ∀ S : Finset I, S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, R i j) :
    ∃ y, SubtourFeasible y ∧
      objective (fun i j ↦ (f i j : ℝ)) y ≤ 1 := by
  classical
  have hcases := short_orders R hmin hmax hr hstrong
  have hnp (i j) : n i ≠ p j := (hpn j i).symm
  have hpiff (i j) : p i = p j ↔ i = j := hp.eq_iff
  have hniff (i j) : n i = n j ↔ i = j := hnn.eq_iff
  have znp {i j} (h : R i j) : (f (n i) (p j) : ℝ) = 0 := by
    rw [hR i j h]
    norm_num
  have zpn {i j} (h : R j i) : (f (p i) (n j) : ℝ) = 0 := by
    rw [hfs, hR j i h]
    norm_num
  have lePN (i j) : (f (p i) (n j) : ℝ) ≤ 1 := by
    exact_mod_cast hPN i j
  have leNP (i j) : (f (n i) (p j) : ℝ) ≤ 1 := by
    rw [hfs]
    exact lePN j i
  have lePP {i j a} (hi : R a i) (hj : R a j) :
      (f (p i) (p j) : ℝ) ≤ 1 := by
    exact_mod_cast hPP i j a hi hj
  have zNN {i j a} (hi : R i a) (hj : R j a) :
      (f (n i) (n j) : ℝ) = 0 := by
    rw [hNN i j a hi hj]
    norm_num
  let e : I × Bool → V
    | (i, false) => p i
    | (i, true) => n i
  have he : Function.Injective e := by
    rintro ⟨i, s⟩ ⟨j, t⟩ hij
    cases s <;> cases t
    · simp only [e] at hij
      exact Prod.ext (hp hij) rfl
    · exact (hpn i j (by simpa only [e] using hij)).elim
    · exact (hnp i j (by simpa only [e] using hij)).elim
    · simp only [e] at hij
      exact Prod.ext (hnn hij) rfl
  rcases hcases with h2 | h3 | h4 | h5
  · obtain ⟨hcard, a, b, hab, habR⟩ := h2
    apply list_price hn f hfs (p a) [n a, p b, n b]
    · simp [List.nodup_cons, hpiff, hniff, hpn, hnp, hab, Ne.symm hab]
    · simp [hv, hcard]
    · simp only [pathCost]
      rw [zpn (hr a), znp habR, zpn (hr b)]
      simpa using leNP b a
  · obtain ⟨hcard, a, b, c, hnd, hab, hbc⟩ := h3
    apply list_price hn f hfs (p a) [n a, p b, n b, p c, n c]
    · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
        not_false_eq_true] at hnd ⊢
      aesop
    · simp [hv, hcard]
    · simp only [pathCost]
      rw [zpn (hr a), znp hab, zpn (hr b), znp hbc, zpn (hr c)]
      simpa using leNP c a
  · obtain ⟨hcard, a, b, c, d, hnd, hchain | hfork⟩ := h4
    · apply list_price hn f hfs (p a) [n a, p b, n b, p c, n c, p d, n d]
      · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
          not_false_eq_true] at hnd ⊢
        aesop
      · simp [hv, hcard]
      · simp only [pathCost]
        rw [zpn (hr a), znp hchain.1, zpn (hr b), znp hchain.2.1,
          zpn (hr c), znp hchain.2.2, zpn (hr d)]
        simpa using leNP d a
    · apply list_price hn f hfs (p a) [n a, p b, n c, p c, n b, p d, n d]
      · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
          not_false_eq_true] at hnd ⊢
        aesop
      · simp [hv, hcard]
      · simp only [pathCost]
        rw [zpn (hr a), znp hfork.1, zpn hfork.2.2.1, znp (hr c),
          zpn hfork.2.1, znp hfork.2.2.2, zpn (hr d)]
        simpa using leNP d a
  · obtain ⟨hcard, a, b, c, d, x, hnd, hshape⟩ := h5
    have hneq := hnd
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
      List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true] at hneq
    rcases hneq with ⟨⟨hab, hac, had, hax⟩, ⟨hbc, hbd, hbx'⟩,
      ⟨hcd, hcx'⟩, hdx⟩
    have hba := Ne.symm hab
    have hca := Ne.symm hac
    have hda := Ne.symm had
    have hxa := Ne.symm hax
    have hcb := Ne.symm hbc
    have hdb := Ne.symm hbd
    have hxb := Ne.symm hbx'
    have hdc := Ne.symm hcd
    have hxc := Ne.symm hcx'
    have hxd := Ne.symm hdx
    rcases hshape with hpath | hbx | hcx | hfour | hfour' | hsix | hstar
    · apply list_price hn f hfs (p a)
          [n a, p b, n b, p c, n c, p d, n d, p x, n x]
      · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
          not_false_eq_true] at hnd ⊢
        aesop
      · simp [hv, hcard]
      · simp only [pathCost]
        rw [zpn (hr a), znp hpath.1, zpn (hr b), znp hpath.2.1,
          zpn (hr c), znp hpath.2.2.1, zpn (hr d), znp hpath.2.2.2, zpn (hr x)]
        simpa using leNP x a
    · apply list_price hn f hfs (p a)
          [n a, p b, n x, p x, n b, p c, n c, p d, n d]
      · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
          not_false_eq_true] at hnd ⊢
        aesop
      · simp [hv, hcard]
      · simp only [pathCost]
        rw [zpn (hr a), znp hbx.1, zpn hbx.2.2.2.2, znp (hr x),
          zpn hbx.2.2.2.1, znp hbx.2.1, zpn (hr c), znp hbx.2.2.1, zpn (hr d)]
        simpa using leNP d a
    · apply list_price hn f hfs (n d)
          [p d, n c, p x, n x, p c, n b, p b, n a, p a]
      · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
          not_false_eq_true] at hnd ⊢
        aesop
      · simp [hv, hcard]
      · simp only [pathCost]
        rw [znp (hr d), zpn hcx.2.2.1, znp hcx.2.2.2.1, zpn (hr x),
          znp hcx.2.2.2.2, zpn hcx.2.1, znp (hr b), zpn hcx.1, znp (hr a)]
        simpa using lePN a d
    · apply list_price hn f hfs (p c)
          [n b, p a, n a, p b, n d, p d, n c, p x, n x]
      · change ([(c, false), (b, true), (a, false), (a, true), (b, false),
          (d, true), (d, false), (c, true), (x, false), (x, true)].map e).Nodup
        apply List.Nodup.map he
        simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
          not_false_eq_true, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
          and_false, false_and, hab, hba, hac, hca, had, hda, hax, hxa,
          hbc, hcb, hbd, hdb, hbx', hxb, hcd, hdc, hcx', hxc, hdx, hxd,
          List.not_mem_nil, List.nodup_nil, and_true, true_and]
      · simp [hv, hcard]
      · simp only [pathCost]
        rw [zpn hfour.2.2.1, znp hfour.2.1, zpn (hr a), znp hfour.1,
          zpn hfour.2.2.2.1, znp (hr d), zpn hfour.2.2.2.2.1,
          znp hfour.2.2.2.2.2, zpn (hr x)]
        simpa only [zero_add, add_zero] using leNP x c
    · apply list_price hn f hfs (n b)
          [p c, n d, p d, n c, p a, n a, p b, n x, p x]
      · change ([(b, true), (c, false), (d, true), (d, false), (c, true),
          (a, false), (a, true), (b, false), (x, true), (x, false)].map e).Nodup
        apply List.Nodup.map he
        simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
          not_false_eq_true, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
          and_false, false_and, hab, hba, hac, hca, had, hda, hax, hxa,
          hbc, hcb, hbd, hdb, hbx', hxb, hcd, hdc, hcx', hxc, hdx, hxd,
          List.not_mem_nil, List.nodup_nil, and_true, true_and]
      · simp [hv, hcard]
      · simp only [pathCost]
        rw [znp hfour'.2.2.1, zpn hfour'.1, znp (hr d), zpn hfour'.2.1,
          znp hfour'.2.2.2.1, zpn (hr a), znp hfour'.2.2.2.2.1,
          zpn hfour'.2.2.2.2.2, znp (hr x)]
        simpa only [zero_add, add_zero] using lePN x b
    · obtain ⟨y, hya, hyx⟩ := hsix.2.2.2.1
      obtain ⟨z, hdz, hxz⟩ := hsix.2.2.2.2
      apply list_price hn f hfs (p a)
          [n a, p b, n b, p c, n c, p d, n d, n x, p x]
      · change ([(a, false), (a, true), (b, false), (b, true), (c, false),
          (c, true), (d, false), (d, true), (x, true), (x, false)].map e).Nodup
        apply List.Nodup.map he
        simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
          not_false_eq_true, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
          and_false, false_and, hab, hba, hac, hca, had, hda, hax, hxa,
          hbc, hcb, hbd, hdb, hbx', hxb, hcd, hdc, hcx', hxc, hdx, hxd,
          List.not_mem_nil, List.nodup_nil, and_true, true_and]
      · simp [hv, hcard]
      · simp only [pathCost]
        rw [zpn (hr a), znp hsix.1, zpn (hr b), znp hsix.2.1,
          zpn (hr c), znp hsix.2.2.1, zpn (hr d), zNN hdz hxz,
          znp (hr x)]
        have hle := lePP hya hyx
        rw [hfs] at hle
        simpa only [zero_add, add_zero] using hle
    · apply list_price hn f hfs (n b)
          [p a, n a, n c, p c, p d, n d, p b, n x, p x]
      · change ([(b, true), (a, false), (a, true), (c, true), (c, false),
          (d, false), (d, true), (b, false), (x, true), (x, false)].map e).Nodup
        apply List.Nodup.map he
        simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
          not_false_eq_true, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
          and_false, false_and, hab, hba, hac, hca, had, hda, hax, hxa,
          hbc, hcb, hbd, hdb, hbx', hxb, hcd, hdc, hcx', hxc, hdx, hxd,
          List.not_mem_nil, List.nodup_nil, and_true, true_and]
      · simp [hv, hcard]
      · simp only [pathCost]
        rw [znp (hstar a).1, zpn (hr a), zNN (hstar a).2 (hstar c).2,
          znp (hr c), zpn (hr d), znp (hstar d).2, zpn (hstar x).2,
          znp (hr x), zpn (hstar x).1]
        simpa only [zero_add, add_zero] using lePP (hstar c).1 (hstar d).1

#print axioms matched_tour

end

end HalfCuts
