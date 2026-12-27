import TripleLines.Pins
import TripleLines.Coarsen
import TripleLines.Join

/-!
# The full repair price at a six-edge join

Each side pays for its own labels. If the six links have three changes,
each removed edge can cost a unit on each side. The fifth spare edge
on the colored side pays for the last possible loss.
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    {g : E ⊕ Fin 3 → V × V} {k : E ⊕ Fin 3 → Fin 4}
    {h : F → W × W} {a : Fin 3 → W × W} {r : Fin 3 → F → Bool}
variable {Y : Type} [DecidableEq Y]

omit [Fintype E] [Fintype V] [Fintype W] in
private theorem two_tuples (g : E ⊕ Fin 3 → V × V) (a : Fin 3 → W × W)
    (c : V ⊕ W → Fin 3 × Bool → Y) (y z : Fin 3 × Bool → Y) (hne : y ≠ z)
    (ht : ∀ e, c (ends g a e).1 = c (ends g a e).2 →
      c (ends g a e).1 = y ∨ c (ends g a e).1 = z)
    (hf : ∀ i, ∃ j, c (.inl (g (.inr j)).1) i = c (.inl (g (.inr j)).2) i) :
    let X := (changes (g ∘ Sum.inr) (c ∘ Sum.inl)).card
    let Y := (changes a (c ∘ Sum.inr)).card
    let L := (changes (ends g a) c).card
    (L = 0 → X ≤ 2 ∧ Y ≤ 2) ∧
    (L = 1 → X = 3 → ∃ t, ∀ i, c (.inl (g (.inr i)).1) = t ∨ c (.inl (g (.inr i)).2) = t) := by
  intro X Y' L
  let p (i : Fin 3) (b : Bool) := c (ends g a (i,b)).1
  let q (i : Fin 3) (b : Bool) := c (ends g a (i,b)).2
  let D := changes (ends g a) c
  have he (i b) (h : (i,b) ∉ D) : p i b = q i b :=
    Classical.byContradiction fun hn => h (mem_filter.mpr ⟨mem_univ _,hn⟩)
  constructor
  · intro h
    have hc : D = ∅ := card_eq_zero.mp h
    have hh (i b) := he i b (by simp [hc])
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hne
    obtain ⟨i,hi⟩ := hf s
    change p i false s = p i true s at hi
    have heq : p i false = p i true := by
      rcases show p i false = y ∨ p i false = z from ht _ (hh i false) with h₁|h₁ <;>
        rcases show p i true = y ∨ p i true = z from ht _ (hh i true) with h₂|h₂ <;>
        rw [h₁,h₂] at hi ⊢ <;> first | rfl | exact False.elim (hs hi) | exact False.elim (hs hi.symm)
    have hs' {R : Finset (Fin 3)} (hi : i ∉ R) : R.card ≤ 2 := by
      have hlt := card_lt_card (ssubset_iff_of_subset (subset_univ R) |>.mpr ⟨i,mem_univ _,hi⟩)
      rw [card_univ,Fintype.card_fin] at hlt
      omega
    exact ⟨hs' (fun h => (mem_filter.mp h).2 heq),
      hs' (fun h => (mem_filter.mp h).2 ((hh i false).symm.trans (heq.trans (hh i true))))⟩
  intro hl hx
  have hall : changes (g ∘ Sum.inr) (c ∘ Sum.inl) = univ :=
    eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hx)
  have hne' (i) : p i false ≠ p i true :=
    (mem_filter.mp (show i ∈ changes (g ∘ Sum.inr) (c ∘ Sum.inl) by rw [hall]; simp)).2
  obtain ⟨⟨j,b⟩,hj⟩ := card_eq_one.mp (show D.card = 1 from hl)
  have ht' : p j (!b) = y ∨ p j (!b) = z := ht _ (he j (!b) (by simp [hj]))
  refine ⟨p j (!b),fun i => ?_⟩
  change p i false = _ ∨ p i true = _
  by_cases hij : i = j
  · subst i; cases b <;> simp
  have hf' (d) : p i d = y ∨ p i d = z := ht _ (he i d (by simp [hj,hij]))
  rcases hf' false with h₁|h₁ <;> rcases hf' true with h₂|h₂ <;>
    rcases ht' with ht'|ht' <;> first
      | exact .inl (h₁.trans ht'.symm)
      | exact .inr (h₂.trans ht'.symm)
      | exact False.elim (hne' i (h₁.trans h₂.symm))

private theorem price_count {u v l x y a b d m : ℕ} (hx : x ≤ 3) (hy : y ≤ 3)
    (hu : a = 0 ∨ 2 * a + 4 ≤ u + x) (hv : b = 0 ∨ 2 * b + 4 ≤ v + y)
    (hm : m ≤ 3) (h₁ : m ≤ u) (h₂ : m ≤ v)
    (hc : (d ≤ a + b ∧ x ≤ l ∧ y ≤ l ∧ (x = l → x = 3 → a ≠ 0 → 2 * a + 4 < u + x)) ∨
      (0 < a ∧ 0 < b ∧ d + 1 ≤ a + b ∧
        (d + 1 = a + b → (l = 0 → x ≤ 2 ∧ y ≤ 2) ∧
          (l = 1 → x = 3 → 2 * a + 4 < u + x))) ∨
      (l = 6 ∧ d ≤ a + b + 1)) :
    2 * (d + m) ≤ u + v + l := by
  rcases hc with ⟨_,_,_,hs⟩|⟨_,_,_,hs⟩|⟨_,_⟩
  · by_cases he : x = l ∧ x = 3
    · have := hs he.1 he.2
      omega
    omega
  · by_cases he : d + 1 = a + b
    · obtain ⟨hz,hj⟩ := hs he
      by_cases hl : l = 0
      · have := hz hl
        omega
      by_cases hh : l = 1 ∧ x = 3
      · have := hj hh.1 hh.2
        omega
      omega
    omega
  omega

private theorem joined_count [DecidableEq V] [DecidableEq E]
    (hw : WideTriples g k) (hp : Proper g k)
    (hk : Function.Injective (fun i => k (.inr i))) (hs : spread g) (h6 : SixCuts g)
    (hb : Spare (Sum.elim h a) (fun j => Sum.elim (r j) (ports (cut k) j)))
    (f : Fin 3 × Bool → V ⊕ W → Y)
    (hf : ∀ i, Flat (extend g h a) (color (extendRows (cut k) r i.1) i.2) (f i))
    (hg : ∀ i, Flat g (color (cut k i.1) i.2) (f i ∘ Sum.inl))
    (u v m : ℕ) (hm : m ≤ 3) (h₁ : m ≤ u) (h₂ : m ≤ v)
    (h₃ : (changes (g ∘ Sum.inl) (fun x i => f i (.inl x))).card ≤ u)
    (h₄ : (changes h (fun x i => f i (.inr x))).card ≤ v) :
    2 * ((∑ i, deficit (f i)) + m) ≤
      u + v + (changes (ends g a) (fun x i => f i x)).card := by
  let c (x) i := f i x
  let x := (changes (g ∘ Sum.inr) (c ∘ Sum.inl)).card
  let y := (changes a (c ∘ Sum.inr)).card
  have hx : x ≤ 3 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hy : y ≤ 3 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hl (i : Fin 3 × Bool) (t : Fin 3) (b : Bool) (ht : t ∈ color (ports (cut k) i.1) i.2) :
      f i (.inl (side (g (.inr t)) b)) = f i (.inr (side (a t) b)) :=
    hf i (.inr (.inl (t,b))) (by simpa [color,extendRows,ports] using ht)
  have hu := hw.pin_price hp hk hs h6 (fun i => f i ∘ Sum.inl) hg
  have hv := test_changes (k := Sum.elim h a)
      (q := fun j => Sum.elim (r j) (ports (cut k) j)) hb (fun i => f i ∘ Sum.inr) (by
    rintro i (e|t) he
    · exact hf i (.inr (.inr e)) (by simpa [color,extendRows] using he)
    have ht : t ∈ color (ports (cut k) i.1) i.2 := by simpa [color] using he
    have hh := hg i (.inr t) (by simpa [color,ports] using ht)
    exact (hl i t false ht).symm.trans (hh.trans (hl i t true ht)))
  have hB : (∑ i, deficit (f i ∘ Sum.inr)) = 0 ∨ 2 * (∑ i, deficit (f i ∘ Sum.inr)) + 4 ≤
      v + y := by
    refine hv.imp_right fun hv' => hv'.trans ?_
    refine le_trans (le_of_eq ?_) (Nat.add_le_add_right h₄ y)
    simp only [y,c,changes,card_filter,Fintype.sum_sum_type,Function.comp_apply,
      Sum.elim_inl,Sum.elim_inr]
  have hA : (∑ i, deficit (f i ∘ Sum.inl)) = 0 ∨ 2 * (∑ i, deficit (f i ∘ Sum.inl)) + 4 ≤
      u + x := hu.imp_right fun hu' => hu'.1.trans (Nat.add_le_add_right h₃ _)
  apply price_count hx hy hA hB hm h₁ h₂
  have hh := join_count (Fintype.card_fin _) g a f (by
    refine ⟨(0,false),fun i _ => ?_⟩
    obtain ⟨t,ht⟩ := (small_ports hk i).1
    exact ⟨_,_,hl i t false ht⟩)
  rcases hh with h'|⟨ha,hb',hd,hd'⟩|h'
  · left
    refine ⟨h'.1,h'.2.1,h'.2.2.1,fun he h3 hne => ?_⟩
    obtain ⟨z,hz⟩ := h'.2.2.2 he
    exact lt_of_lt_of_le ((hu.resolve_left hne).2 h3 z hz) (Nat.add_le_add_right h₃ _)
  · right
    left
    refine ⟨ha,hb',hd,fun heq => ?_⟩
    obtain ⟨z,w,hn,ht⟩ := hd' heq
    obtain ⟨hh₁,hh₂⟩ := two_tuples g a c z w hn ht (by
      intro i
      obtain ⟨t,ht⟩ := (small_ports hk i).1
      exact ⟨t,hg i (.inr t) (by simpa [color,ports] using ht)⟩)
    refine ⟨hh₁,fun h1 h3 => ?_⟩
    obtain ⟨z,hz⟩ := hh₂ h1 h3
    exact lt_of_lt_of_le ((hu.resolve_left ha.ne').2 h3 z hz) (Nat.add_le_add_right h₃ _)
  exact .inr (.inr h')

theorem change_map {D A T Z : Type} [Fintype D] [DecidableEq T] [DecidableEq Z]
    (f : A → T) (φ : T → Z) (d : D → A × A) :
    (changes d (φ ∘ f)).card ≤ (changes d f).card := by
  refine card_le_card fun e he => mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
  exact (mem_filter.mp he).2 (congrArg φ h)

/-- Choose any three colors on the first side. Match the three binary choices
on the other side. No connection or pairing condition on active links remains. -/
theorem WideTriples.join_budget [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (hw : WideTriples g k) (hp : Proper g k)
    (hk : Function.Injective (fun i => k (.inr i))) (hs : spread g) (h6 : SixCuts g)
    (hb : SixRows (Sum.elim h a) (fun j => Sum.elim (r j) (ports (cut k) j)))
    (hs' : spread (Sum.elim h a)) (h6' : SixCuts (Sum.elim h a))
    (P : Finset (E ⊕ Fin 3 × Bool ⊕ F)) (f : Fin 3 × Bool → V ⊕ W → Y)
    (hf : ∀ i e, e ∈ color (extendRows (cut k) r i.1) i.2 ∨ e ∉ P →
      f i (extend g h a e).1 = f i (extend g h a e).2) :
    2 * (∑ i, deficit (f i)) ≤ P.card := by
  classical
  have ht := Reserve.rows (hw.reserve hp (g (.inr 0)).1) (hw.quartic hp) hp
  have hflat (i) : Flat (extend g h a) (color (extendRows (cut k) r i.1) i.2) (f i) :=
    fun e he => hf i e (.inl he)
  obtain ⟨φ,B,hφ,hd,_,hm,hm'⟩ := coarsen_pairs hk ht f hflat
  let m := B.card
  let c x i := f i x
  let q (t : Fin 3 × Bool → Y) i := φ i (t i)
  let u := (changes (g ∘ Sum.inl) (c ∘ Sum.inl)).card
  let v := (changes h (c ∘ Sum.inr)).card
  have hm3 : m ≤ 3 := hm'.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have hu : m ≤ u := hm.trans (pin_bound hs h6 ht.cuts (c ∘ Sum.inl))
  have hv : m ≤ v := hm'.trans (pin_bound hs' h6' hb.cuts (c ∘ Sum.inr))
  have hh := joined_count hw hp hk hs h6 hb.budget
    (fun i => φ i ∘ f i) (fun i => (hflat i).comp _) hφ u v m hm3 hu hv
    (change_map (c ∘ Sum.inl) q _) (change_map (c ∘ Sum.inr) q _)
  have hsub : changes (extend g h a) c ⊆ P := by
    intro e he
    by_contra hn
    exact (mem_filter.mp he).2 (funext fun i => hf i e (Or.inr hn))
  have hc : u + v + (changes (ends g a) c).card ≤ P.card := by
    refine le_trans (le_of_eq ?_) (card_le_card hsub)
    simp only [u,v,changes,card_filter,Fintype.sum_sum_type,ends,extend,Function.comp_apply]
    omega
  exact (Nat.mul_le_mul_left 2 hd).trans (hh.trans
    ((Nat.add_le_add_left (change_map c q _) _).trans hc))

#print axioms WideTriples.join_budget

end
end RailBridge.PairRank
