import Prescribed.Frequencies
import SearchLaw.Rows

/-!
# Incidence at the two terminals and the other two contacts

The edges at x have frequency one third. Search the graph without r and x from y.
A group of two edges at a contact needs no split. Its separation count follows
from the third edge and the parity at that contact.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}
variable {D : Finset E} {L : Finset (SearchGroup V E)} {c : SearchGroup V E}
    {v : V} {q : ℕ} {X : Fin (3*q) → Finset E}

omit [Fintype V] in
theorem odd_iff_terminal {B : Finset E} {T : Finset V}
    (h : ∀ z : V → ZMod 2, (∑ e ∈ B, (z (g e).1 + z (g e).2)) = ∑ v ∈ T, z v)
    (v : V) : Odd (B ∩ star g v).card ↔ v ∈ T := by
  let z : V → ZMod 2 := fun a => if a = v then 1 else 0
  have eq : ((B ∩ star g v).card : ZMod 2) = ∑ u ∈ T, z u := by
    rw [← h z,star,inter_filter,inter_univ,← sum_boole]
    refine sum_congr rfl fun e _ => ?_
    by_cases ha : (g e).1 = v <;> by_cases hb : (g e).2 = v <;> simp [z,ha,hb]
    decide
  rw [← Nat.not_even_iff_odd,← ZMod.eq_zero_iff_even,eq]
  by_cases hv : v ∈ T <;> simp [z,hv]

omit [Fintype V] in
theorem terminal_degree {B : Finset E}
    (h : ∀ z : V → ZMod 2, (∑ e ∈ B, (z (g e).1 + z (g e).2)) = z x + z y)
    (hv : v ≠ x) : Odd (B ∩ star g v).card ↔ v = y := by
  by_cases hxy : x = y
  · have he : EvenState g B := fun z => by rw [h z,hxy,show ∀ a : ZMod 2, a+a=0 by decide]
    exact iff_of_false (Nat.not_odd_iff_even.mpr (CycleMidpoint.degree_even he v)) (hxy ▸ hv)
  have ht := odd_iff_terminal (g := g) (B := B) (T := {x,y})
    (fun z => (h z).trans (sum_pair hxy).symm) v
  simpa [hv] using ht

omit [Fintype V] [Fintype E] in
theorem third_contact_bit {P Y : Finset E} {e : E}
    (he : e ∉ P) (heq : ∀ i, X i ∩ Y = X i ∩ insert e P)
    (hp : ∀ i, Odd (X i ∩ Y).card ↔ v = y)
    (hc : (∑ i, if e ∈ X i then 1 else 0) = q * (if v = y then 1 else 2)) :
    (∑ i, if Odd (X i ∩ P).card then 1 else 0) = q * 2 := by
  have h (i) : (X i ∩ Y).card = (X i ∩ P).card + (if e ∈ X i then 1 else 0) := by
    rw [heq i]
    by_cases hi : e ∈ X i
    · rw [if_pos hi,show X i ∩ insert e P = insert e (X i ∩ P) by
        ext u; by_cases hu : u = e <;> simp [hu,hi],card_insert_of_not_mem (by simp [he])]
    rw [if_neg hi,add_zero,show X i ∩ insert e P = X i ∩ P by
      ext u; by_cases hu : u = e <;> simp [hu,hi]]
  by_cases hv : v = y
  · have hz (i) (_ : i ∈ univ) :
        (if Odd (X i ∩ P).card then 1 else 0) + (if e ∈ X i then 1 else 0) = 1 := by
      obtain ⟨k,hk⟩ := (hp i).mpr hv
      rw [h i] at hk
      simp only [← Nat.not_even_iff_odd,Nat.even_iff]
      by_cases hi : e ∈ X i <;> simp [hi] at hk ⊢ <;> omega
    have hs := sum_congr rfl hz
    rw [sum_add_distrib,hc,if_pos hv,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
    omega
  rw [if_neg hv] at hc
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hc
  have hk := Nat.not_odd_iff_even.mp (mt (hp i).mp hv)
  rw [h i] at hk
  simp only [Nat.even_iff,← Nat.not_even_iff_odd] at hk ⊢
  by_cases hi : e ∈ X i <;> simp [hi] at hk ⊢ <;> omega


variable {U : Finset V}

theorem Touch.residual_three (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) : (star g x \ star g r).card = 3 := by
  have h₁ := card_pos.mpr hx.2
  have h₂ := SixCuts.simple hg h6 hn _ _ hx.1
  have h := card_sdiff_add_card_inter (star g x) (star g r)
  rw [inter_comm,hg.degree] at h
  omega

theorem SearchGroups.without_two (h : SearchGroups g y U L)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hu : insert y U = (univ.erase r).erase x)
    (hc : c ∈ L) :
    c.center ∈ insert y U ∧ c.center ≠ r ∧ c.center ≠ x ∧
    c.edges ⊆ star g c.center \ (star g r ∪ star g x) := by
  obtain ⟨hi,hs⟩ := h.incident _ hc
  have ht := mem_inside.mp (h.sub hc hi)
  have hce : c.center ∈ insert y U := by
    rcases (CycleMidpoint.star_iff hl).mp (hs hi) with e|e
    · exact e ▸ ht.1
    exact e ▸ ht.2
  refine ⟨hce,?_,?_,fun e he => mem_sdiff.mpr ⟨hs he,?_⟩⟩
  · rw [hu] at hce
    exact (mem_erase.mp (mem_erase.mp hce).2).1
  · rw [hu] at hce
    exact (mem_erase.mp hce).1
  have hm := mem_inside.mp (h.sub hc he)
  rw [hu] at hm
  simp only [mem_erase,mem_univ,true_and,and_true] at hm
  simpa only [mem_union,CycleMidpoint.star_iff hl,not_or] using
    And.intro (And.intro hm.1.2 hm.2.2) (And.intro hm.1.1 hm.2.1)

theorem SearchGroups.contact_single (h : SearchGroups g y U L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hu : insert y U = (univ.erase r).erase x)
    (hy : ∀ b ∈ L, b.center = y → b.edges = star g y \ (star g r ∪ star g x))
    (hd : LowEdges L D) (hx : star g x \ star g r ⊆ D)
    (hc : c ∈ L) (ht : Touch g r c.center) (h₂ : c.edges.card = 2) :
    ∃ e, e ∉ c.edges ∧ star g c.center \ star g r = insert e c.edges ∧
      (e ∈ D ↔ c.center = y) := by
  obtain ⟨hce,_,_,hs⟩ := h.without_two hl hu hc
  let Y := star g c.center \ star g r
  have he : c.edges ⊆ Y := by
    intro e he
    obtain ⟨h₁,h₃⟩ := mem_sdiff.mp (hs he)
    exact mem_sdiff.mpr ⟨h₁,fun hh => h₃ (mem_union_left _ hh)⟩
  have hY : Y.card = 3 := ht.residual_three hg h6 hn
  obtain ⟨e,heq⟩ := card_eq_one.mp (show (Y \ c.edges).card = 1 by rw [card_sdiff he,hY,h₂])
  have he' : e ∈ Y \ c.edges := heq.symm ▸ mem_singleton_self _
  obtain ⟨hi,ho⟩ := mem_sdiff.mp he'
  refine ⟨e,ho,?_,?_⟩
  · exact eq_of_subset_of_card_le (insert_subset hi he) (by
      rw [card_insert_of_not_mem ho,h₂]; exact hY.le) |>.symm
  by_cases hv : c.center = y
  · refine iff_of_true (hx (mem_sdiff.mpr ⟨?_,(mem_sdiff.mp hi).2⟩)) hv
    by_contra ho'
    apply ho
    rw [hy _ hc hv,← hv]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun h => (mem_union.mp h).elim
      (mem_sdiff.mp hi).2 ho'⟩
  obtain ⟨b,hb,hh⟩ := h.parent_outside hc ((mem_insert.mp hce).resolve_left hv)
  have hh' := (h.without_two hl hu hb).2.2.2 (h.incident b hb).1
  have hb' : b.link ∈ Y \ c.edges := mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hh).1,fun h => (mem_sdiff.mp hh').2
      (mem_union_left _ h)⟩,(mem_sdiff.mp hh).2⟩
  rw [heq,mem_singleton] at hb'
  rw [← hb']
  exact iff_of_false (hd b hb).1 hv


/-- The contact group contains an edge of each row, even without a mark. -/
theorem SearchGroups.contact_hit (h : SearchGroups g y U L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hu : insert y U = (univ.erase r).erase x)
    (hy : ∀ b ∈ L, b.center = y → b.edges = star g y \ (star g r ∪ star g x))
    (hd : LowEdges L D) (hx : star g x \ star g r ⊆ D)
    (hc : c ∈ L) (ht : Touch g r c.center) (hs : 2 ≤ c.edges.card)
    (hr : ∀ i, Disjoint (X i) (star g r))
    (hp : ∀ i, Odd (X i ∩ star g c.center).card ↔ c.center = y)
    (hb : ∀ e ∉ star g r, (∑ i, if e ∈ X i then 1 else 0) =
       q * (if e ∈ D then 1 else 2)) (i : Fin (3*q)) : (X i ∩ c.edges).Nonempty := by
  obtain ⟨hce,_,_,he⟩ := h.without_two hl hu hc
  have hsub : c.edges ⊆ star g c.center \ star g r := by
    intro e he'
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (he he')
    exact mem_sdiff.mpr ⟨ha,fun hh => hb (mem_union_left _ hh)⟩
  have hrg (j) : X j ∩ star g c.center = X j ∩ (star g c.center \ star g r) := by
    rw [← inter_sdiff_assoc]
    exact (sdiff_eq_self_of_disjoint ((hr j).mono_left inter_subset_left)).symm
  by_cases h₂ : c.edges.card = 2
  · obtain ⟨e,hout,heq,hde⟩ := h.contact_single hg hl h6 hn hu hy hd hx hc ht h₂
    have hn : e ∉ star g r :=
      (mem_sdiff.mp (show e ∈ star g c.center \ star g r by rw [heq]; simp)).2
    refine pair_hit (D := X) h₂ (fun a ha => ?_) (third_contact_bit hout
      (fun j => (hrg j).trans (by rw [heq])) hp ?_) i
    · have hy := (hd c hc).2
      rw [h₂,if_neg (by decide)] at hy
      have hnd : a ∉ D := fun hi => (card_pos.mpr
        ⟨a,mem_inter.mpr ⟨hi,ha⟩⟩).ne' hy
      rw [hb a (mem_sdiff.mp (hsub ha)).2,if_neg hnd]
    rw [hb e hn,if_congr hde rfl rfl]
  have heq := eq_of_subset_of_card_le hsub (by rw [ht.residual_three hg h6 hn]; omega)
  have hcy : c.center = y := by
    by_contra hny
    obtain ⟨b,hb,hh⟩ := h.parent_outside hc ((mem_insert.mp hce).resolve_left hny)
    have hh' := (h.without_two hl hu hb).2.2.2 (h.incident b hb).1
    apply (mem_sdiff.mp hh).2
    rw [heq]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hh).1,fun h => (mem_sdiff.mp hh').2 (mem_union_left _ h)⟩
  rw [heq,← hrg]
  obtain ⟨k,hk⟩ := (hp i).mpr hcy
  exact card_pos.mp (by omega)

#print axioms SearchGroups.contact_hit

end
end RailBridge.Paired
