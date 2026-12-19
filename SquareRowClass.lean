import SquareClasses
import SquareRowParity

/-!
# Row changes in a series class

If the two rows change together, one repair prevents all row changes in its class.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ} {a : I → Bool}

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem split_row_sum {f : V → Bool} (hg : Rows v x a f)
    {i : I} (hi : Crosses v f i) {u : V → Bool}
    (hm : delta v a u i false = delta v a u i true) :
    (∑ s : Bool, if f (tip v a i s false) then bit (delta v a u i s) else 0) =
      bit (delta v a u i false) := by
  have hd : f (tip v a i false false) ≠ f (tip v a i true false) := by
    rw [hg.diagonal, hg.diagonal]
    exact (hg.along hi).different
  cases h0 : f (tip v a i false false) <;>
    cases h1 : f (tip v a i true false) <;>
    cases d0 : delta v a u i false <;>
    cases d1 : delta v a u i true <;> simp_all [Fintype.sum_bool, bit]

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem constant_row_sum_even {f : V → Bool} (hg : Rows v x a f)
    {i : I} (hi : ¬ Crosses v f i) {u : V → Bool}
    (hm : delta v a u i false = delta v a u i true) :
    Even (∑ s : Bool, if f (tip v a i s false) then bit (delta v a u i s) else 0) := by
  have hd : f (tip v a i false false) = f (tip v a i true false) := by
    rw [hg.diagonal, hg.diagonal]
    exact not_ne_iff.mp hi
  cases h0 : f (tip v a i false false) <;>
    cases h1 : f (tip v a i true false) <;>
    cases d0 : delta v a u i false <;>
    cases d1 : delta v a u i true <;> simp_all [Fintype.sum_bool, bit]

private theorem Selection.class_delta (L : Selection v x a) (h : Point v x)
    (hn : 3 ≤ Fintype.card V) {f : V → Bool}
    (hu : ∀ u w, 1 ≤ x u w → f u = f w)
    (hm : ∀ i, delta v a f i false = delta v a f i true)
    {i : I} (hi : L.r i ≠ i) :
    delta v a f i false = delta v a f (L.r i) false := by
  let g := L.shore i
  let q := fun k => ∑ s : Bool,
    if g (tip v a k s false) then bit (delta v a f k s) else 0
  have htotal : Even (∑ k, q k) := h.row_even hn (L.rows i) hu
  have hcross (k : I) : Crosses v g k ↔ k = L.r i ∨ k = i := L.ends hi k
  have hqi : q i = bit (delta v a f i false) := by
    apply split_row_sum (L.rows i) ((hcross i).mpr (.inr rfl)) (hm i)
  have hqr : q (L.r i) = bit (delta v a f (L.r i) false) := by
    apply split_row_sum (L.rows i) ((hcross (L.r i)).mpr (.inl rfl)) (hm (L.r i))
  let K := (univ.erase i).erase (L.r i)
  have hrest : Even (∑ k ∈ K, q k) := by
    apply Finset.even_sum
    intro k hk
    apply constant_row_sum_even (L.rows i) _ (hm k)
    intro hc
    have hk' := (hcross k).mp hc
    have hkr : k ≠ L.r i := (mem_erase.mp hk).1
    have hki : k ≠ i := by
      intro he
      subst k
      exact (mem_erase.mp (mem_erase.mp hk).2).1 rfl
    exact hk'.elim hkr hki
  have hrmem : L.r i ∈ univ.erase i := mem_erase.mpr ⟨hi,mem_univ _⟩
  have hsumr := sum_erase_add (univ.erase i) q hrmem
  have hsumi := sum_erase_add univ q (mem_univ i)
  have hdecomp : (∑ k, q k) = (q i + q (L.r i)) + ∑ k ∈ K, q k := by
    change (∑ k ∈ univ, q k) = _
    rw [← hsumi, ← hsumr]
    unfold K
    omega
  rw [hdecomp, Nat.even_add] at htotal
  have hp : Even (q i + q (L.r i)) := htotal.mpr hrest
  rw [hqi, hqr] at hp
  cases hdi : delta v a f i false <;>
    cases hdr : delta v a f (L.r i) false <;> simp_all [bit]

theorem Selection.paired_zero (L : Selection v x a) (h : Point v x)
    (hn : 3 ≤ Fintype.card V) {f : V → Bool}
    (hu : ∀ u w, 1 ≤ x u w → f u = f w)
    (hm : ∀ i, delta v a f i false = delta v a f i true)
    (z : Bool) (active : ∀ i, L.b i ≠ L.c i)
    (hr : ∀ i, L.repair z i = true → delta v a f i (L.opt i) = false) :
    ∀ i s, delta v a f i s = false := by
  intro i s
  obtain ⟨j,hclass,hrepair⟩ := L.repaired h.toFrame z i (active _)
  have hj : L.r j ≠ j := by
    intro he
    unfold Selection.repair at hrepair
    simp [he,active] at hrepair
    cases z
    · simp at hrepair
      have hc := (L.right j (active j)).1
      exact hc hrepair
    · simp at hrepair
      have hb := (L.left j (active j)).1
      exact hb hrepair
  have hj0 : delta v a f j false = false := by
    have hopt := hr j hrepair
    cases ho : L.opt j
    · simpa [ho] using hopt
    · rw [hm j]
      simpa [ho] using hopt
  have hroot : delta v a f (L.r j) false = false := by
    rw [← L.class_delta h hn hu hm hj]
    exact hj0
  have hri : L.r i = L.r j := hclass
  by_cases hi : L.r i = i
  · have hie : i = L.r j := hi.symm.trans hri
    subst i
    cases s
    · exact hroot
    · rw [← hm (L.r j)]
      exact hroot
  have hi0 : delta v a f i false = false := by
    rw [L.class_delta h hn hu hm hi, hri]
    exact hroot
  cases s
  · exact hi0
  · rw [← hm i]
    exact hi0

#print axioms Selection.paired_zero

end
end SquareAxes
