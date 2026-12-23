import RootTrace
import IncidenceFlow

/-!
# Uniform moments of even signs

The uniform law on all parity states has zero pair correlations.
Its fourth moments detect four-edge stars and are nonnegative.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

abbrev EvenColors (g : E → V × V) := {x : E → Bool // Parity g x}

omit [Fintype V] in
private theorem EvenColors.sum_change (q : E → Bool) (hq : Parity g q)
    (F : (E → Bool) → ℝ) :
    ∑ x : EvenColors g, F (fun e => x.val e ^^ q e) = ∑ x : EvenColors g, F x.val := by
  let t : EvenColors g → EvenColors g := fun x => ⟨fun e => x.val e ^^ q e, x.property.xor hq⟩
  have ht : Function.Involutive t := fun x => Subtype.ext (funext fun e => by simp [t])
  exact Equiv.sum_comp ht.toPerm (fun x => F x.val)

private theorem shade_xor (a b : Bool) : shade (a ^^ b) = shade a * shade b := by
  cases a <;> cases b <;> norm_num [shade]

omit [Fintype V] in
private theorem parity_bits_of_even {Y : Finset E} (hy : EvenState g Y) :
    Parity g (fun e => decide (e ∈ Y)) := by
  intro v
  have h := even_inter_border hy {v}
  have he : border g {v} = star g v := by ext; simp [star, border]
  rw [he, inter_comm] at h
  have ha : star g v ∩ Y = (star g v).filter fun e => e ∈ Y := by ext; simp
  rw [ha, card_filter] at h
  convert h using 1
  exact sum_congr rfl fun e _ => by by_cases heY : e ∈ Y <;> simp [heY]

private theorem parity_of_flow (hg : Quartic g) {z : E → ZMod 2} (hz : Binary.Flow g z) :
    Parity g (fun e => decide (z e = 1)) := by
  have hfalse : Parity g (fun _ => false) := by intro v; simp
  have hG : EvenState g univ := by simpa [color] using even_color hfalse hg false
  have he := hz.even hG true
  simpa [color] using parity_bits_of_even he

private theorem pair_toggle (hg : Quartic g) {e f : E} (hef : e ≠ f) :
    ∃ q : E → Bool, Parity g q ∧ q e = true ∧ q f = false := by
  obtain ⟨z, hz, he, hf, _⟩ := incidence_flow hg.cuts hef
  refine ⟨fun a => decide (z a = 1), parity_of_flow hg hz, ?_, ?_⟩
  · simp [he]
  · simp [hf]

private theorem avoid_four (hg : Quartic g) (hc : SixCuts g)
    {e f a b : E} (hef : e ≠ f) (hea : e ≠ a) (heb : e ≠ b)
    (hfa : f ≠ a) (hfb : f ≠ b) (hab : a ≠ b)
    (hn : ∀ v, ¬ (e ∈ star g v ∧ f ∈ star g v ∧ a ∈ star g v ∧ b ∈ star g v)) :
    Connected g (univ \ {e, f, a, b}) := by
  intro z hz u v
  by_contra huv
  let U := univ.filter fun w => z w = z u
  have hu : U.Nonempty := ⟨u, by simp [U]⟩
  have hv : Uᶜ.Nonempty := ⟨v, by simp [U, Ne.symm huv]⟩
  have hu' : 0 < U.card := card_pos.mpr hu
  have hv' : 0 < Uᶜ.card := card_pos.mpr hv
  have hsub : border g U ⊆ {e, f, a, b} := by
    intro d hd
    by_contra hd'
    have hdT : d ∈ univ \ {e, f, a, b} := mem_sdiff.mpr ⟨mem_univ _, hd'⟩
    exact (mem_border.mp hd) (by simp [U, hz d hdT])
  have hcard : (border g U).card ≤ 4 := by
    refine (card_le_card hsub).trans ?_
    simp [hef, hea, heb, hfa, hfb, hab]
  have hsmall : U.card = 1 ∨ Uᶜ.card = 1 := by
    by_contra h
    push_neg at h
    have hcut := hc U (by omega) (by omega)
    rw [← card_border_eq_boundary] at hcut
    omega
  rcases hsmall with hU | hU
  · obtain ⟨w, hw⟩ := card_eq_one.mp hU
    rw [hw] at hsub
    have hs : border g {w} = star g w := by ext; simp [star, border]
    rw [hs] at hsub
    have heq : star g w = {e, f, a, b} :=
      eq_of_subset_of_card_le hsub (by simp [hg.degree, hef, hea, heb, hfa, hfb, hab])
    exact hn w (by simp [heq])
  · obtain ⟨w, hw⟩ := card_eq_one.mp hU
    have hs : border g U = star g w := by
      rw [← border_compl g U, hw]
      ext
      simp [star, border]
    rw [hs] at hsub
    have heq : star g w = {e, f, a, b} :=
      eq_of_subset_of_card_le hsub (by simp [hg.degree, hef, hea, heb, hfa, hfb, hab])
    exact hn w (by simp [heq])

private theorem four_toggle (hg : Quartic g) (hc : SixCuts g)
    {e f a b : E} (hef : e ≠ f) (hea : e ≠ a) (heb : e ≠ b)
    (hfa : f ≠ a) (hfb : f ≠ b) (hab : a ≠ b)
    (hn : ∀ v, ¬ (e ∈ star g v ∧ f ∈ star g v ∧ a ∈ star g v ∧ b ∈ star g v)) :
    ∃ q : E → Bool, Parity g q ∧ q e = true ∧ q f = false ∧ q a = false ∧ q b = false := by
  let R : Finset E := {e}
  let T : Finset E := univ \ {e, f, a, b}
  have hd : Disjoint R T := by simp [R, T]
  have hconn : Connected g T := avoid_four hg hc hef hea heb hfa hfb hab hn
  obtain ⟨Y, hR, hY, hy⟩ := free_correction R T hd
    (odd_connection R T (fun z hz u v _ _ => hconn z hz u v))
  let q : E → Bool := fun d => decide (d ∈ Y)
  refine ⟨q, by simpa only [q] using parity_bits_of_even hy, ?_, ?_, ?_, ?_⟩
  · have heY : e ∈ Y := hR (by simp [R])
    simp [q, heY]
  all_goals
    apply decide_eq_false
    intro hm
    have hm' := hY hm
    simp only [R, T, mem_union, mem_singleton, mem_sdiff, mem_univ, true_and] at hm'
    aesop

theorem pair_sum_zero (hg : Quartic g) {e f : E} (hef : e ≠ f) :
    ∑ x : EvenColors g, shade (x.val e) * shade (x.val f) = 0 := by
  obtain ⟨q, hq, he, hf⟩ := pair_toggle hg hef
  have hs := EvenColors.sum_change q hq (fun x => shade (x e) * shade (x f))
  have hflip (x : EvenColors g) :
      shade (x.val e ^^ q e) * shade (x.val f ^^ q f) =
        -(shade (x.val e) * shade (x.val f)) := by
    rw [shade_xor, shade_xor, he, hf]
    cases hxe : x.val e <;> cases hxf : x.val f <;> norm_num [shade]
  rw [sum_congr rfl fun x _ => hflip x, sum_neg_distrib] at hs
  linarith

theorem four_sum_zero (hg : Quartic g) (hc : SixCuts g)
    {e f a b : E} (hef : e ≠ f) (hea : e ≠ a) (heb : e ≠ b)
    (hfa : f ≠ a) (hfb : f ≠ b) (hab : a ≠ b)
    (hn : ∀ v, ¬ (e ∈ star g v ∧ f ∈ star g v ∧ a ∈ star g v ∧ b ∈ star g v)) :
    ∑ x : EvenColors g,
      shade (x.val e) * shade (x.val f) * shade (x.val a) * shade (x.val b) = 0 := by
  obtain ⟨q, hq, he, hf, ha, hb⟩ := four_toggle hg hc hef hea heb hfa hfb hab hn
  have hs := EvenColors.sum_change q hq
    (fun x => shade (x e) * shade (x f) * shade (x a) * shade (x b))
  have hflip (x : EvenColors g) :
      shade (x.val e ^^ q e) * shade (x.val f ^^ q f) *
          shade (x.val a ^^ q a) * shade (x.val b ^^ q b) =
        -(shade (x.val e) * shade (x.val f) * shade (x.val a) * shade (x.val b)) := by
    rw [shade_xor, shade_xor, shade_xor, shade_xor, he, hf, ha, hb]
    cases hxe : x.val e <;> cases hxf : x.val f <;>
      cases hxa : x.val a <;> cases hxb : x.val b <;> norm_num [shade]
  rw [sum_congr rfl fun x _ => hflip x, sum_neg_distrib] at hs
  linarith

omit [Fintype V] in
theorem four_character (e f a b : E) :
    (∀ x : EvenColors g,
      shade (x.val e) * shade (x.val f) * shade (x.val a) * shade (x.val b) = 1) ∨
    (∑ x : EvenColors g,
      shade (x.val e) * shade (x.val f) * shade (x.val a) * shade (x.val b)) = 0 := by
  by_cases hn : ∃ q : EvenColors g,
      shade (q.val e) * shade (q.val f) * shade (q.val a) * shade (q.val b) < 0
  · right
    obtain ⟨q, hq⟩ := hn
    have hq' : shade (q.val e) * shade (q.val f) * shade (q.val a) * shade (q.val b) = -1 := by
      cases hqe : q.val e <;> cases hqf : q.val f <;>
        cases hqa : q.val a <;> cases hqb : q.val b <;>
          simp_all [shade] <;> norm_num at hq ⊢
    have hs := EvenColors.sum_change q.val q.property
      (fun x => shade (x e) * shade (x f) * shade (x a) * shade (x b))
    have hflip (x : EvenColors g) :
        shade (x.val e ^^ q.val e) * shade (x.val f ^^ q.val f) *
            shade (x.val a ^^ q.val a) * shade (x.val b ^^ q.val b) =
          -(shade (x.val e) * shade (x.val f) * shade (x.val a) * shade (x.val b)) := by
      simp only [shade_xor]
      calc
        _ = (shade (x.val e) * shade (x.val f) * shade (x.val a) * shade (x.val b)) *
            (shade (q.val e) * shade (q.val f) * shade (q.val a) * shade (q.val b)) := by ring
        _ = _ := by rw [hq']; ring
    rw [sum_congr rfl fun x _ => hflip x, sum_neg_distrib] at hs
    linarith
  · push_neg at hn
    left
    intro x
    have h := hn x
    revert h
    cases x.val e <;> cases x.val f <;> cases x.val a <;> cases x.val b <;>
      norm_num [shade]

private theorem shade_four_of_even (u v w z : Bool)
    (h : Even (u.toNat + v.toNat + w.toNat + z.toNat)) :
    shade u * shade v * shade w * shade z = 1 := by
  rcases h with ⟨k, hk⟩
  cases u <;> cases v <;> cases w <;> cases z <;> norm_num [shade] at hk ⊢ <;> omega

omit [Fintype V] in
private theorem star_four_product (hg : Quartic g)
    {e f a b : E} (hef : e ≠ f) (hea : e ≠ a) (heb : e ≠ b)
    (hfa : f ≠ a) (hfb : f ≠ b) (hab : a ≠ b) {v : V}
    (hv : e ∈ star g v ∧ f ∈ star g v ∧ a ∈ star g v ∧ b ∈ star g v)
    (x : EvenColors g) :
    shade (x.val e) * shade (x.val f) * shade (x.val a) * shade (x.val b) = 1 := by
  have hsub : {e, f, a, b} ⊆ star g v := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp only [hv]
  have heq : {e, f, a, b} = star g v :=
    eq_of_subset_of_card_le hsub (by simp [hg.degree, hef, hea, heb, hfa, hfb, hab])
  have hp := x.property v
  rw [← heq] at hp
  simp [hef, hea, heb, hfa, hfb, hab, Ne.symm hef, Ne.symm hea, Ne.symm heb,
    Ne.symm hfa, Ne.symm hfb, Ne.symm hab] at hp
  exact shade_four_of_even _ _ _ _ (by simpa [Nat.add_assoc] using hp)

/-- The uniform parity law has the required second and fourth moments. -/
theorem even_sign_law (h4 : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hc : SixCuts g) :
    let I := EvenColors g
    let p : I → ℝ := fun _ => 1 / Fintype.card I
    let x : I → E → Bool := fun i => i.val
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Parity g (x i)) ∧
      (∀ e f, e ≠ f → ∑ i, p i * (shade (x i e) * shade (x i f)) = 0) ∧
      (∀ e f a b, 0 ≤ ∑ i, p i *
        (shade (x i e) * shade (x i f) * shade (x i a) * shade (x i b))) ∧
      (∀ e f a b, e ≠ f → e ≠ a → e ≠ b → f ≠ a → f ≠ b → a ≠ b →
        (∑ i, p i * (shade (x i e) * shade (x i f) * shade (x i a) * shade (x i b))) =
          ∑ v : V, if e ∈ star g v ∧ f ∈ star g v ∧ a ∈ star g v ∧ b ∈ star g v
            then (1 : ℝ) else 0) := by
  intro I p x
  have hI : Nonempty I := ⟨⟨fun _ => false, by intro v; simp⟩⟩
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card I ≠ 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [p]
    positivity
  · simp only [p, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · exact fun i => i.property
  · intro e f hef
    simp only [p, x, ← Finset.mul_sum]
    rw [pair_sum_zero hg hef, mul_zero]
  · intro e f a b
    simp only [p, x, ← Finset.mul_sum]
    refine mul_nonneg (by positivity) ?_
    rcases four_character (g := g) e f a b with h|h
    · exact sum_nonneg fun x _ => le_trans zero_le_one (h x).ge
    · exact h.ge
  · intro e f a b hef hea heb hfa hfb hab
    let P (v : V) := e ∈ star g v ∧ f ∈ star g v ∧ a ∈ star g v ∧ b ∈ star g v
    by_cases hv : ∃ v, P v
    · obtain ⟨v, hv⟩ := hv
      have hs := SixCuts.simple hg hc h4
      have hone : ∀ w, P w ↔ w = v := by
        intro w
        constructor
        · intro hw
          by_contra hwv
          rcases hv with ⟨hev, hfv, hav, hbv⟩
          rcases hw with ⟨hew, hfw, haw, hbw⟩
          have hsub : {e, f, a, b} ⊆ star g v ∩ star g w := by
            apply subset_inter
            · intro d hd
              simp only [mem_insert, mem_singleton] at hd
              rcases hd with rfl | rfl | rfl | rfl <;> assumption
            · intro d hd
              simp only [mem_insert, mem_singleton] at hd
              rcases hd with rfl | rfl | rfl | rfl <;> assumption
          have hle := card_le_card hsub
          have hsmall := hs v w (Ne.symm hwv)
          simp [hef, hea, heb, hfa, hfb, hab] at hle
          omega
        · rintro rfl
          exact hv
      have hprod : ∀ i : I,
          shade (x i e) * shade (x i f) * shade (x i a) * shade (x i b) = 1 :=
        fun i => star_four_product hg hef hea heb hfa hfb hab hv i
      simp_rw [hprod]
      rw [show (∑ i : I, p i * 1) = 1 by simpa using (show ∑ i : I, p i = 1 by
        simp only [p, sum_const, card_univ, nsmul_eq_mul]; field_simp)]
      simp only [P] at hone
      simp_rw [hone]
      simp
    · push_neg at hv
      have hz := four_sum_zero hg hc hef hea heb hfa hfb hab hv
      have hz' : ∑ i : I,
          shade (x i e) * shade (x i f) * shade (x i a) * shade (x i b) = 0 := by
        simpa only [x] using hz
      simp only [p, ← Finset.mul_sum, hz', mul_zero]
      simp [P, hv]

#print axioms even_sign_law

end
end RailBridge.Paired
