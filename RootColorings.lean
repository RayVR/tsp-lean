import InteriorEdgeRank
import ThreeMarks
import FreeCorrection
import FirstTour

/-!
# Even colors with fixed root bits

All colorings with the given root bits have equal probability.
A change on an even edge set away from the root preserves this distribution.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {w : E → ℝ} {y : E → Bool}

/-- An even extension of the specified root bits. -/
abbrev RootColors (g : E → Option V × Option V) (y : E → Bool) :=
  {x : E → Bool // Parity g x ∧ ∀ e ∈ star g none, x e = y e}

omit [Fintype V] in
theorem RootColors.sum_change (q : E → Bool) (hp : Parity g q)
    (hz : ∀ d ∈ star g none, q d = false) (F : (E → Bool) → ℝ) :
    ∑ x : RootColors g y, F (fun d => x.val d ^^ q d) = ∑ x : RootColors g y, F x.val := by
  let t : RootColors g y → RootColors g y := fun x => ⟨fun d => x.val d ^^ q d,
    x.property.1.xor hp,fun d hd => by simp [hz d hd,x.property.2 d hd]⟩
  have ht : Function.Involutive t := fun x => Subtype.ext (funext fun d => by simp [t])
  exact Equiv.sum_comp ht.toPerm (fun x => F x.val)

omit [Fintype V] in
theorem bits_of_even {X : Finset E} (hx : EvenState g X) :
    Parity g (fun d => decide (d ∈ X)) := by
  intro v
  have h := even_inter_border hx {v}
  have he : border g {v} = star g v := by ext; simp [star,border]
  rw [he,inter_comm] at h
  have ha : star g v ∩ X = (star g v).filter fun d => d ∈ X := by ext; simp
  rw [ha,card_filter] at h
  convert h using 1
  exact sum_congr rfl fun d _ => by by_cases h : d ∈ X <;> simp [h]

/-- A connected set away from the root can correct all other parities. -/
theorem root_correction {R T : Finset E} (o : V)
    (ht : Connected (interior g o) T) (hd : Disjoint R T)
    (he : Even (R ∩ star g none).card) :
    ∃ X, R ⊆ X ∧ X ⊆ R ∪ T ∧ Parity g (fun e => decide (e ∈ X)) := by
  have hz : border g {none} = star g none := by ext; simp [star,border]
  obtain ⟨X,hR,hT,hx⟩ := free_correction (g := g) R T hd (odd_connection R T (by
    intro f hf u v hu hv
    have hno : ¬Odd (R ∩ border g {none}).card := by rwa [hz,Nat.not_odd_iff_even]
    rcases u with _|u
    · exact (hno hu).elim
    rcases v with _|v
    · exact (hno hv).elim
    apply ht (f ∘ some) _ u v
    intro e h
    rcases ha : g e with ⟨_|a,_|b⟩ <;> simp [interior,ha]
    simpa [ha] using hf e h))
  exact ⟨X,hR,hT,bits_of_even hx⟩

theorem RootColors.nonempty_of_even (o : V) (hg : Quartic g)
    (hy : Even (∑ e ∈ star g none, (y e).toNat)) : Nonempty (RootColors g y) := by
  let S := star g none
  let R := S.filter fun d => y d = true
  have hc : Connected (interior g o) Sᶜ := by
    intro f hf
    apply interior_connected hg o f
    intro d _
    by_cases hd : d ∈ S
    · rcases h : g d with ⟨_|a,_|b⟩ <;> simp [S,star,h,interior] at hd ⊢
    exact hf d (mem_compl.mpr hd)
  have hr : R ⊆ S := filter_subset _ _
  have he : Even (R ∩ S).card := by
    rw [inter_eq_left.mpr hr]
    unfold R
    rw [card_filter]
    convert hy using 1
    exact sum_congr rfl fun d _ => by cases h : y d <;> simp [h]
  obtain ⟨X,hR,hX,hp⟩ := root_correction (R := R) o hc
    (disjoint_left.mpr fun e h h' => mem_compl.mp h' (hr h)) he
  refine ⟨_,hp,fun d hd => ?_⟩
  have hx : d ∈ X ↔ y d = true := by
    refine ⟨fun h => (mem_filter.mp (show d ∈ R from ?_)).2,fun h => hR (mem_filter.mpr ⟨hd,h⟩)⟩
    exact (mem_union.mp (hX h)).resolve_right (fun hh => mem_compl.mp hh hd)
  simp [hx]

end
end RailBridge.Paired

/-!
# Four states with the same probability

Remove the root and one other vertex. The rest stays connected.
Thus each state at this vertex is possible with fixed root bits.
The changes between states give bijections of the sets of colorings.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {v : V} {y : E → Bool}

private theorem six_at_side (hg : Quartic g) (hc : SixCuts g)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    {A : Finset (Option V)} (ha : A.Nonempty) (h0 : none ∉ A) (hv : some v ∉ A)
    (ht : border g A ⊆ star g none ∪ star g (some v)) : 6 ≤ (border g A).card := by
  by_cases hl : 2 ≤ A.card
  · rw [card_border_eq_boundary]
    apply hc _ hl
    exact one_lt_card.mpr ⟨none,mem_compl.mpr h0,some v,mem_compl.mpr hv,by simp⟩
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show A.card = 1 by have := card_pos.mpr ha; omega)
  rw [show border g {a} = star g a by ext; simp [star,border]] at ht
  have hb : star g a ⊆ (star g a ∩ star g none) ∪ (star g a ∩ star g (some v)) :=
    by rw [← inter_union_distrib_left]; exact subset_inter (Subset.refl _) ht
  have hle := (card_le_card hb).trans (card_union_le _ _)
  have h₁ := hs a none (fun e => h0 (by simp [e]))
  have h₂ := hs a (some v) (fun e => hv (by simp [e]))
  rw [hg.degree] at hle
  omega

theorem connect_without_two (hg : Quartic g) (hc : SixCuts g)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    {f : Option V → Bool} (hf : ∀ e ∉ star g none ∪ star g (some v), f (g e).1 = f (g e).2)
    (a b : Option V) (ha : a ≠ none) (ha' : a ≠ some v)
    (hb : b ≠ none) (hb' : b ≠ some v) : f a = f b := by
  by_contra h
  let S := star g none ∪ star g (some v)
  let A (k : Bool) := univ.filter fun z => z ≠ none ∧ z ≠ some v ∧ f z = k
  have hsub (k) : border g (A k) ⊆ S := by
    intro e he
    by_contra he'
    have heq := hf _ he'
    have hl : (g e).1 = none ↔ (g e).2 = none := by
      simpa [star,not_or,decide_eq_decide] using (not_or.mp (mt mem_union.mpr he')).1
    have hr : (g e).1 = some v ↔ (g e).2 = some v := by
      simpa [star,not_or,decide_eq_decide] using (not_or.mp (mt mem_union.mpr he')).2
    exact (mem_border.mp he) (by simp [A,hl,hr,heq])
  have hsep : Disjoint (border g (A (f a))) (border g (A (f b))) := by
    rw [disjoint_left]
    intro e he he'
    have hn := hsub _ he
    have hl : (g e).1 = none ∨ (g e).1 = some v ∨ (g e).2 = none ∨ (g e).2 = some v := by
      simp [S,star] at hn
      tauto
    rw [mem_border] at he he'
    simp only [A,mem_filter,mem_univ,true_and] at he he'
    rcases hl with t|t|t|t <;> simp [t] at he he' <;>
      exact h (he.2.2.symm.trans he'.2.2)
  have hw := (card_le_card (union_subset (hsub (f a)) (hsub (f b)))).trans (card_union_le _ _)
  rw [card_union_of_disjoint hsep,hg.degree,hg.degree] at hw
  have hA (t) (hn : t ≠ none) (hv : t ≠ some v) : 6 ≤ (border g (A (f t))).card :=
    six_at_side hg hc hs (v := v) ⟨t,by simp [A,hn,hv]⟩ (by simp [A]) (by simp [A]) (hsub _)
  have := hA a ha ha'
  have := hA b hb hb'
  omega

/-- A specified change at the second star leaves all root bits fixed. -/
theorem star_change (hg : Quartic g) (hc : SixCuts g)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    {p : Fin 4 → E} (hi : Function.Injective p) (hu : univ.image p = star g (some v))
    (s : Fin 4) :
    ∃ q, Parity g q ∧ (∀ d ∈ star g none, q d = false) ∧
      ∃ b : Bool, ∀ j, q (p j) = (pattern s j ^^ b) := by
  have hj (i) : p i ∈ star g (some v) := hu ▸ mem_image_of_mem _ (mem_univ i)
  have hp : ∃ b, ∀ j, p j ∈ star g none → pattern s j = b := by
    by_cases hh : ∃ i, p i ∈ star g none
    · obtain ⟨i,h⟩ := hh
      refine ⟨pattern s i,fun j h' => ?_⟩
      have ha := card_le_one.mp (hs (some v) none (by simp))
        (p j) (mem_inter.mpr ⟨hj j,h'⟩) (p i) (mem_inter.mpr ⟨hj i,h⟩)
      rw [hi ha]
    push_neg at hh
    exact ⟨false,fun j hj => (hh j hj).elim⟩
  obtain ⟨b,hb⟩ := hp
  let D := univ.filter fun i => (pattern s i ^^ b) = true
  let R := D.image p
  let T := (star g none ∪ star g (some v))ᶜ
  have hv : R ⊆ star g (some v) := hu ▸ image_mono p (subset_univ D)
  have hr : Disjoint R (star g none) := by
    rw [disjoint_left]
    intro e he hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    simp [D,hb j hn] at hj
  have hd : Disjoint R T := disjoint_left.mpr fun e h ht =>
    mem_compl.mp ht (mem_union_right _ (hv h))
  have he : Even R.card := by
    rw [show R = D.image p from rfl,card_image_of_injective _ hi]
    exact (show ∀ i : Fin 4, ∀ c : Bool,
      Even (univ.filter fun j => (pattern i j ^^ c) = true).card by decide) s b
  have ho (a : Option V) (h : Odd (R ∩ border g {a}).card) : a ≠ none ∧ a ≠ some v := by
    rw [show border g {a} = star g a by ext; simp [star,border]] at h
    constructor
    · rintro rfl
      rw [disjoint_iff_inter_eq_empty.mp hr] at h
      simp at h
    · rintro rfl
      rw [inter_eq_left.mpr hv] at h
      exact (Nat.not_odd_iff_even.mpr he) h
  obtain ⟨X,hx,hX,hp⟩ := free_correction (g := g) R T hd
    (odd_connection R T (fun f hf a c ha hc' =>
      connect_without_two hg hc hs (fun e h => hf e (mem_compl.mpr h)) a c
        (ho a ha).1 (ho a ha).2 (ho c hc').1 (ho c hc').2))
  refine ⟨_,bits_of_even hp,fun d hh => decide_eq_false ?_,b,fun j => ?_⟩
  · intro h
    exact (mem_union.mp (hX h)).elim (fun h' => disjoint_left.mp hr h' hh)
      (fun h' => mem_compl.mp h' (mem_union_left _ hh))
  have hmem : p j ∈ X ↔ p j ∈ R :=
    ⟨fun h => (mem_union.mp (hX h)).resolve_right (fun h' =>
      mem_compl.mp h' (mem_union_right _ (hj j))),fun h => hx h⟩
  simp [hmem,R,hi.eq_iff,D]
  cases pattern s j <;> cases b <;> decide

private theorem change_injective (x : Fin 4 → Bool) :
    Function.Injective fun s => cutState fun j => x j ^^ pattern s j := by
  have h : ∀ a b c : Bool, ∀ s t : Fin 4,
      cutState (fun j => ![a,b,c,false] j ^^ pattern s j) =
      cutState (fun j => ![a,b,c,false] j ^^ pattern t j) → s = t := by decide
  exact fun s t => h (x 0) (x 1) (x 2) s t

/-- Four times the total price of one star on the slice. -/
theorem uniform_site (hg : Quartic g) (hc : SixCuts g)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1) (y : E → Bool)
    {p : Fin 4 → E} (hi : Function.Injective p) (hu : univ.image p = star g (some v))
    (z : Fin 4 → ℝ) :
    4 * (∑ x : RootColors g y, z (cutState (x.val ∘ p))) =
      Fintype.card (RootColors g y) * ∑ j, z j := by
  choose q hp h0 b hb using star_change hg hc hs hi hu
  let r (x : RootColors g y) (s : Fin 4) := cutState (fun i => x.val (p i) ^^ pattern s i)
  have hin (x) : Function.Bijective (r x) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨change_injective (x.val ∘ p),rfl⟩
  have hr (s) : ∑ x : RootColors g y, z (r x s) = ∑ x : RootColors g y, z (cutState (x.val ∘ p)) := by
    rw [← RootColors.sum_change (y := y) _ (hp s) (h0 s) (fun a => z (cutState (a ∘ p)))]
    refine sum_congr rfl fun x _ => ?_
    simp only [r,Function.comp_def,hb,← Bool.xor_assoc,cutState_flip]
  calc
    _ = ∑ s, ∑ x : RootColors g y, z (r x s) := by simp [hr]
    _ = _ := by
      rw [sum_comm]
      have he (x) : (∑ s, z (r x s)) = ∑ s, z s := Equiv.sum_comp (Equiv.ofBijective _ (hin x)) z
      simp_rw [he]
      rw [sum_const,card_univ,nsmul_eq_mul]

#print axioms uniform_site

end
end RailBridge.Paired
