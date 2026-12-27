import TripleLines.Deficit
import Prescribed.Separators

/-!
# The color that misses an even cut of size six

Each color has an even number of edges in this cut.
The other three colors need three edges or more.
Thus the four counts are two, two, two and zero.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {k : E → Fin 4}
    {l : V → I} {T R J : Finset I} {H : Finset E}
variable {a b c : Fin 4}

def WideTriples (g : E → V × V) (k : E → Fin 4) :=
  ∀ d, CubicBound g (univ.filter fun e => k e ≠ d)

theorem WideTriples.triples (hw : WideTriples g k) : Triples g k := fun d => (hw d).connected

omit [Fintype V] [DecidableEq V] in
theorem three_eq {d : Fin 4} (h : ∀ i, i ≠ d ↔ i = a ∨ i = b ∨ i = c) :
    three k a b c = univ.filter fun e => k e ≠ d := by
  ext e
  simp only [in_three,mem_filter,mem_univ,true_and,h]

theorem Proper.color_mod_two (hp : Proper g k) (U : Finset V) (d : Fin 4) :
    ((edges k d ∩ border g U).card : ZMod 2) = U.card := by
  let f (v : V) : ZMod 2 := if v ∈ U then 1 else 0
  have hs := hp.label_sum d f
  have h₁ : ∑ v, f v = (U.card : ZMod 2) := by
    simp [f,← sum_filter]
  have h₂ : ∑ e ∈ edges k d, (f (g e).1 + f (g e).2) =
      ((edges k d ∩ border g U).card : ZMod 2) := by
    simp only [border,inter_filter,inter_univ]
    rw [← sum_boole]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : (g e).1 ∈ U <;> by_cases h' : (g e).2 ∈ U <;> simp [h,h',f]
    decide
  rw [h₁,h₂] at hs
  exact hs.symm

theorem Proper.color_parity (hp : Proper g k) {U : Finset V} (hu : Even U.card) (d : Fin 4) :
    Even (edges k d ∩ border g U).card := by
  rw [even_iff_two_dvd,← ZMod.natCast_zmod_eq_zero_iff_dvd,hp.color_mod_two,
    ZMod.natCast_zmod_eq_zero_iff_dvd,← even_iff_two_dvd]
  exact hu

omit [Fintype V] [DecidableEq V] in
theorem color_sum (k : E → Fin 4) (B : Finset E) :
    ∑ d, (edges k d ∩ B).card = B.card := by
  simp only [edges,filter_inter,univ_inter,card_filter]
  rw [sum_comm]
  simp

omit [Fintype V] [DecidableEq V] in
theorem other_three (k : E → Fin 4) (B : Finset E) (d : Fin 4) :
    (edges k d ∩ B).card + ((univ.filter fun e => k e ≠ d) ∩ B).card = B.card := by
  simp only [edges,filter_inter,univ_inter]
  rw [card_filter,card_filter,← sum_add_distrib]
  simpa using (sum_congr (s₁ := B) (s₂ := B) rfl (f := fun e =>
    (if k e = d then 1 else 0 : ℕ) + (if k e ≠ d then 1 else 0)) (g := fun _ => 1)
    (fun e _ => by by_cases h : k e = d <;> simp [h]))

private theorem omitted (n : Fin 4 → ℕ) (he : ∀ d, Even (n d)) (hu : ∀ d, n d ≤ 3)
    (hs : ∑ d, n d = 6) : ∃ w, ∀ d, n d = if d = w then 0 else 2 := by
  have ha (d) : n d = 0 ∨ n d = 2 := by
    obtain ⟨p,hp⟩ := he d
    have := hu d
    omega
  have hz : ∃ d, n d = 0 := by
    by_contra! hh
    have eq (d) := (ha d).resolve_left (hh d)
    simp [eq] at hs
  obtain ⟨w,hw⟩ := hz
  refine ⟨w,?_⟩
  have hb (d) : n d ≤ if d = w then 0 else 2 := by
    split
    · subst d
      exact hw.le
    have := ha d
    omega
  have ht : ∑ d : Fin 4, (if d = w then 0 else 2 : ℕ) = 6 := by
    fin_cases w <;> decide
  exact fun d => (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hb i)).mp (hs.trans ht.symm) d
    (mem_univ _)

theorem missed_color (hp : Proper g k) (hw : WideTriples g k) {U : Finset V}
    (hu : Even U.card) (h6 : (border g U).card = 6) :
    ∃ w, ∀ d, (edges k d ∩ border g U).card = if d = w then 0 else 2 := by
  refine omitted _ (hp.color_parity hu) ?_ ((color_sum k _).trans h6)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (border g U).card by omega)
  have hn := mem_border.mp he
  have h₁ : U.Nonempty := by
    by_cases h : (g e).1 ∈ U
    · exact ⟨_,h⟩
    exact ⟨(g e).2,by simpa [h] using hn⟩
  have h₂ : Uᶜ.Nonempty := by
    by_cases h : (g e).1 ∈ U
    · exact ⟨(g e).2,mem_compl.mpr (by simpa [h] using hn)⟩
    exact ⟨_,mem_compl.mpr h⟩
  intro d
  have := (hw d).1 _ h₁ h₂
  have := other_three k (border g U) d
  omega

#print axioms missed_color

end
end RailBridge.PairRank
