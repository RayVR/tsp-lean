import SquareWeights

/-!
# Double slots on a fiber set

Each fiber in `U` has two square slots from `T`.
Each cut on `F` crosses an even number of squares in `T`.
A partition of the slots of `T` gives two sets with one slot in each fiber of `U`.
-/

namespace FundamentalMatch

open Finset FractionalCuts

variable {I W F : Type} [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {pi : W → F}

omit [DecidableEq F] in
private lemma end_mem_of_mem_T (U : Finset F) (T : Finset I)
    (hT : ∀ i ∈ T, (squareEnds v pi i).1 ∈ U ∧ (squareEnds v pi i).2 ∈ U)
    {x : I × Bool} (hx : x.1 ∈ T) :
    pi (v (x.1, x.2, false)) ∈ U := by
  cases hb : x.2
  · exact (hT x.1 hx).1
  · exact (hT x.1 hx).2

private lemma ne_bool_mod_two (a b : Bool) :
    (if a ≠ b then 1 else 0) % 2 = (b.toNat + a.toNat) % 2 := by
  cases a <;> cases b <;> decide

private lemma two_slots_even_cut (U : Finset F) (T : Finset I)
    (hT : ∀ i ∈ T, (squareEnds v pi i).1 ∈ U ∧ (squareEnds v pi i).2 ∈ U)
    (htwo : ∀ z ∈ U, ((T ×ˢ (univ : Finset Bool)).filter fun x =>
      pi (v (x.1, x.2, false)) = z).card = 2)
    (g : F → Bool) :
    Even (T.filter fun i =>
      g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card := by
  let f : I × Bool → ℕ := fun x => (g (pi (v (x.1, x.2, false)))).toNat
  have hmaps : ∀ x ∈ T ×ˢ (univ : Finset Bool), pi (v (x.1, x.2, false)) ∈ U := by
    intro x hx
    exact end_mem_of_mem_T U T hT (mem_product.mp hx).1
  have hpart :
      ∑ x ∈ T ×ˢ (univ : Finset Bool), f x = 2 * ∑ z ∈ U, (g z).toNat := by
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    calc
      ∑ x ∈ (T ×ˢ (univ : Finset Bool)).filter (fun x => pi (v (x.1, x.2, false)) = z), f x
        = ∑ _x ∈ (T ×ˢ (univ : Finset Bool)).filter (fun x => pi (v (x.1, x.2, false)) = z),
            (g z).toNat := by
          refine sum_congr rfl fun x hx => ?_
          simp only [f, (mem_filter.mp hx).2]
      _ = ((T ×ˢ (univ : Finset Bool)).filter
            (fun x => pi (v (x.1, x.2, false)) = z)).card * (g z).toNat := by
          simp
      _ = 2 * (g z).toNat := by
          rw [htwo z hz]
  have hedges :
      ∑ x ∈ T ×ˢ (univ : Finset Bool), f x =
        ∑ i ∈ T, ((g (squareEnds v pi i).2).toNat + (g (squareEnds v pi i).1).toNat) := by
    rw [sum_product]
    refine sum_congr rfl fun i _ => ?_
    simp [f, squareEnds, Fintype.sum_bool]
  have hmod :
      (T.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card % 2 = 0 := by
    rw [card_filter, sum_nat_mod]
    have hcongr :
        (∑ i ∈ T, (if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then 1 else 0) % 2) =
          ∑ i ∈ T, ((g (squareEnds v pi i).2).toNat + (g (squareEnds v pi i).1).toNat) % 2 := by
      refine sum_congr rfl fun i _ => ?_
      exact ne_bool_mod_two (g (squareEnds v pi i).1) (g (squareEnds v pi i).2)
    rw [hcongr, ← sum_nat_mod, ← hedges, hpart]
    omega
  exact Nat.even_iff.mpr hmod

private lemma two_slots_split (U : Finset F) (T : Finset I)
    (hT : ∀ i ∈ T, (squareEnds v pi i).1 ∈ U ∧ (squareEnds v pi i).2 ∈ U)
    (htwo : ∀ z ∈ U, ((T ×ˢ (univ : Finset Bool)).filter fun x =>
      pi (v (x.1, x.2, false)) = z).card = 2) :
    ∃ D : Bool → Finset (I × Bool),
      (∀ b, ∀ x ∈ D b, x.1 ∈ T ∧ pi (v (x.1, x.2, false)) ∈ U) ∧
      (∀ b, ∀ x ∈ D b, ∀ y ∈ D b, pi (v (x.1, x.2, false)) = pi (v (y.1, y.2, false)) → x = y) ∧
      ∀ x : I × Bool, x.1 ∈ T → (x ∈ D false ↔ x ∉ D true) := by
  classical
  have hex : ∀ z : ↥U, ∃ p q : I × Bool, p ≠ q ∧
      ((T ×ˢ (univ : Finset Bool)).filter fun x => pi (v (x.1, x.2, false)) = z.val) = {p, q} :=
    fun z => card_eq_two.mp (htwo z.val z.property)
  choose p q hpq hset using hex
  let slot : Bool → ↥U → I × Bool := fun b z => if b then q z else p z
  have hslot_mem (b : Bool) (z : ↥U) :
      slot b z ∈ (T ×ˢ (univ : Finset Bool)).filter fun x =>
        pi (v (x.1, x.2, false)) = z.val := by
    rw [hset z]
    cases b <;> simp [slot]
  have hslot_T (b : Bool) (z : ↥U) : (slot b z).1 ∈ T :=
    (mem_product.mp (mem_filter.mp (hslot_mem b z)).1).1
  have hslot_pi (b : Bool) (z : ↥U) :
      pi (v ((slot b z).1, (slot b z).2, false)) = z.val :=
    (mem_filter.mp (hslot_mem b z)).2
  let D : Bool → Finset (I × Bool) := fun b => U.attach.image (slot b)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro b x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact ⟨hslot_T b z, hslot_pi b z ▸ z.property⟩
  · intro b x hx y hy hxy
    obtain ⟨zx, _, rfl⟩ := mem_image.mp hx
    obtain ⟨zy, _, rfl⟩ := mem_image.mp hy
    have hz : zx = zy := Subtype.ext (by rw [← hslot_pi b zx, ← hslot_pi b zy, hxy])
    rw [hz]
  · intro x hxT
    constructor
    · intro hxf hxt
      obtain ⟨zf, _, hzf⟩ := mem_image.mp hxf
      obtain ⟨zt, _, hzt⟩ := mem_image.mp hxt
      have hz : zf = zt := by
        apply Subtype.ext
        have hf : pi (v (x.1, x.2, false)) = zf.val := hzf ▸ hslot_pi false zf
        have ht : pi (v (x.1, x.2, false)) = zt.val := hzt ▸ hslot_pi true zt
        exact hf.symm.trans ht
      subst hz
      have hpf : p zf = x := by simpa [slot] using hzf
      have hqt : q zf = x := by simpa [slot] using hzt
      exact hpq zf (hpf.trans hqt.symm)
    · intro hnot
      let z : ↥U := ⟨pi (v (x.1, x.2, false)), end_mem_of_mem_T U T hT hxT⟩
      have hxmem : x ∈ ({p z, q z} : Finset (I × Bool)) := by
        rw [← hset z]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hxT, mem_univ x.2⟩, rfl⟩
      rcases mem_insert.mp hxmem with hxp | hxq
      · exact mem_image.mpr ⟨z, mem_attach U z, by simpa [slot] using hxp.symm⟩
      · exfalso
        have hxq' : x = q z := mem_singleton.mp hxq
        exact hnot (mem_image.mpr ⟨z, mem_attach U z, by simpa [slot] using hxq'.symm⟩)

/-- Two slots at each fiber in `U` give even cut counts on `T` and a partition into two sets. -/
theorem two_slots (U : Finset F) (T : Finset I)
    (hT : ∀ i ∈ T, (squareEnds v pi i).1 ∈ U ∧ (squareEnds v pi i).2 ∈ U)
    (htwo : ∀ z ∈ U, ((T ×ˢ (univ : Finset Bool)).filter fun x =>
      pi (v (x.1,x.2,false)) = z).card = 2) :
    (∀ g : F → Bool, Even (T.filter fun i =>
      g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card) ∧
    ∃ D : Bool → Finset (I × Bool),
      (∀ b, ∀ x ∈ D b, x.1 ∈ T ∧ pi (v (x.1,x.2,false)) ∈ U) ∧
      (∀ b, ∀ x ∈ D b, ∀ y ∈ D b, pi (v (x.1,x.2,false)) = pi (v (y.1,y.2,false)) → x = y) ∧
      ∀ x : I × Bool, x.1 ∈ T → (x ∈ D false ↔ x ∉ D true) :=
  ⟨two_slots_even_cut U T hT htwo, two_slots_split U T hT htwo⟩

#print axioms two_slots

end FundamentalMatch
