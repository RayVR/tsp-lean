import TripleCounts
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Common centers for integer triple families

A matching assigns one center slot to each triple copy.
One orientation applies to all single deletions.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- A city has one center slot for each unit of the denominator. -/
abbrev CenterSlot (V : Type) (q : ℕ) := V × Fin q

omit [Fintype V] in
private theorem split_triple (i : V) (T : Finset V) (hT : T.card = 3) (hi : i ∈ T) :
    ∃ a b, (i ≠ a ∧ i ≠ b ∧ a ≠ b) ∧ T = {i, a, b} := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp
    (show (T.erase i).card = 2 by rw [Finset.card_erase_of_mem hi, hT])
  have hn : i ∉ ({a, b} : Finset V) := by
    rw [← he]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨a, b, ⟨hn.1, hn.2, hab⟩, by rw [← he, Finset.insert_erase hi]⟩

private theorem incident_slots_card (q : ℕ) (T : Finset V) (hT : T.card = 3) :
    (Finset.univ.filter fun s : CenterSlot V q => s.1 ∈ T).card = 3 * q := by
  have heq : (Finset.univ.filter fun s : CenterSlot V q => s.1 ∈ T) =
      T ×ˢ (Finset.univ : Finset (Fin q)) := by
    ext s
    simp
  rw [heq, Finset.card_product, hT]
  simp

/-- A regular family of triple copies has one distinct copy for each center slot. -/
theorem triple_center_slots (q : ℕ) (hq : 0 < q) (T : I → Finset V)
    (hthree : ∀ i, (T i).card = 3)
    (hdegree : ∀ v, (Finset.univ.filter fun i => v ∈ T i).card = 3 * q) :
    ∃ h : CenterSlot V q ≃ I, ∀ s, s.1 ∈ T (h s) := by
  let R (s : CenterSlot V q) := Finset.univ.filter fun i => s.1 ∈ T i
  let rel (s : CenterSlot V q) (i : I) := s.1 ∈ T i
  have hright (i : I) :
      (Finset.bipartiteBelow rel (Finset.univ : Finset (CenterSlot V q)) i).card =
        3 * q := by
    change (Finset.univ.filter fun s : CenterSlot V q => s.1 ∈ T i).card = 3 * q
    exact incident_slots_card q (T i) (hthree i)
  have hcard : Fintype.card (CenterSlot V q) = Fintype.card I := by
    have h := Finset.card_mul_eq_card_mul rel
      (s := (Finset.univ : Finset (CenterSlot V q))) (t := (Finset.univ : Finset I))
      (m := 3 * q) (n := 3 * q)
      (fun s _ => by simpa [Finset.bipartiteAbove, rel] using hdegree s.1)
      (fun i _ => hright i)
    simp only [Finset.card_univ] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h
  have hall (A : Finset (CenterSlot V q)) : A.card ≤ (A.biUnion R).card := by
    suffices hmul : A.card * (3 * q) ≤ (A.biUnion R).card * (3 * q) by
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    refine Finset.card_mul_le_card_mul rel (fun s hs => ?_) (fun i hi => ?_)
    · rw [← hdegree s.1]
      refine Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hi).2⟩
      exact Finset.mem_biUnion.mpr ⟨s, hs, hi⟩
    · rw [← hright i]
      exact Finset.card_le_card fun s hs =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
  obtain ⟨h, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective R).mp hall
  let f : CenterSlot V q → I := h
  have hf : Function.Injective f := hinj
  let e : CenterSlot V q ≃ I :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)
  refine ⟨e, fun s => ?_⟩
  exact (Finset.mem_filter.mp (hmem s)).2

omit [DecidableEq I] in
private theorem head_degree (q : ℕ) (T : I → Finset V)
    (hdegree : ∀ v, (Finset.univ.filter fun i => v ∈ T i).card = 3 * q)
    (h : CenterSlot V q ≃ I) (f g : CenterSlot V q → V)
    (hd : ∀ s, s.1 ≠ f s ∧ s.1 ≠ g s ∧ f s ≠ g s)
    (hrow : ∀ s, T (h s) = {s.1, f s, g s}) (v : V) :
    (Finset.univ.filter fun s => f s = v).card +
      (Finset.univ.filter fun s => g s = v).card = 2 * q := by
  have hsum : (∑ s : CenterSlot V q, if v ∈ T (h s) then 1 else 0) = 3 * q := by
    calc
      (∑ s : CenterSlot V q, if v ∈ T (h s) then 1 else 0) =
          ∑ i : I, if v ∈ T i then 1 else 0 := by
            simpa only using
              (h.sum_comp fun i : I => (if v ∈ T i then 1 else 0 : ℕ))
      _ = 3 * q := by simpa [Finset.sum_boole] using hdegree v
  have hterm (s : CenterSlot V q) :
      (if v ∈ T (h s) then 1 else 0) =
        (if s.1 = v then 1 else 0) + (if f s = v then 1 else 0) +
          if g s = v then 1 else 0 := by
    rw [hrow]
    obtain ⟨hsf, hsg, hfg⟩ := hd s
    by_cases hv : v = s.1
    · subst v
      simp [hsf.symm, hsg.symm]
    by_cases hvf : v = f s
    · subst v
      simp [hsf, hfg.symm]
    by_cases hvg : v = g s
    · subst v
      simp [hsg, hfg]
    · simp [hv, hvf, hvg, Ne.symm hv, Ne.symm hvf, Ne.symm hvg]
  simp_rw [hterm] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_boole, Finset.sum_boole] at hsum
  have hcenter : (Finset.univ.filter fun s : CenterSlot V q => s.1 = v).card = q := by
    have heq : (Finset.univ.filter fun s : CenterSlot V q => s.1 = v) =
        ({v} : Finset V) ×ˢ (Finset.univ : Finset (Fin q)) := by
      ext s
      rcases s with ⟨u, k⟩
      simp [eq_comm]
    rw [heq, Finset.card_product]
    simp
  have hsum' : q +
      (Finset.univ.filter fun s : CenterSlot V q => f s = v).card +
      (Finset.univ.filter fun s : CenterSlot V q => g s = v).card = 3 * q := by
    simpa only [hcenter] using hsum
  omega

/-- The exit count has lower bound `2q` for a proper set of size two or more.
After one deletion, the lower bound is `q` for each nonempty proper set. -/
theorem triple_anchor (q : ℕ) (hq : 0 < q) (T : I → Finset V)
    (hthree : ∀ i, (T i).card = 3)
    (hdegree : ∀ v, (Finset.univ.filter fun i => v ∈ T i).card = 3 * q)
    (hsparse : ∀ U : Finset V, 2 ≤ U.card → U ≠ Finset.univ →
      (Finset.univ.filter fun i => T i ⊆ U).card ≤ q * (U.card - 2)) :
    ∃ (h : CenterSlot V q ≃ I) (f g : CenterSlot V q → V),
      (∀ s, T (h s) = {s.1, f s, g s}) ∧
      (∀ s, s.1 ≠ f s ∧ s.1 ≠ g s ∧ f s ≠ g s) ∧
      (∀ v, (Finset.univ.filter fun s => f s = v).card +
        (Finset.univ.filter fun s => g s = v).card = 2 * q) ∧
      (∀ U : Finset V, 2 ≤ U.card → U ≠ univ →
        2*q ≤ (univ.filter fun s : CenterSlot V q =>
          s.1 ∈ U ∧ (f s ∉ U ∨ g s ∉ U)).card) ∧
      (∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
        q ≤ (univ.filter fun s : CenterSlot V q => s.1 ∈ S ∧
          ((f s ∉ S ∧ f s ≠ r) ∨ (g s ∉ S ∧ g s ≠ r))).card) := by
  obtain ⟨h, hh⟩ := triple_center_slots q hq T hthree hdegree
  choose f g hd hrow using fun s => split_triple s.1 (T (h s)) (hthree (h s)) (hh s)
  have hheads := head_degree q T hdegree h f g hd hrow
  have exits (U A : Finset V) (hUcard : 2 ≤ U.card) (hUproper : U ≠ univ)
      (hAU : A ⊆ U) :
      q * A.card ≤ q * (U.card - 2) + (univ.filter fun s : CenterSlot V q =>
        s.1 ∈ A ∧ (f s ∉ U ∨ g s ∉ U)).card := by
    let R := A ×ˢ (univ : Finset (Fin q))
    let B := R.filter fun s => f s ∈ U ∧ g s ∈ U
    have hb : B.card ≤ (univ.filter fun i => T i ⊆ U).card := by
      apply card_le_card_of_injOn (fun s => h s)
      · intro s hs
        obtain ⟨hr,hf,hg⟩ := mem_filter.mp hs
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [hrow]
        simp only [insert_subset_iff,singleton_subset_iff]
        exact ⟨hAU (mem_product.mp hr).1,hf,hg⟩
      exact fun _ _ _ _ he => h.injective he
    have hex : R \ B = (univ.filter fun s : CenterSlot V q =>
        s.1 ∈ A ∧ (f s ∉ U ∨ g s ∉ U)) := by
      ext s
      simp only [B,mem_sdiff,mem_filter,R,mem_product,mem_univ]
      tauto
    have hr : R.card = q * A.card := by simp [R,mul_comm]
    rw [← hex,card_sdiff (show B ⊆ R from filter_subset _ _),hr]
    have := hb.trans (hsparse U hUcard hUproper)
    omega
  refine ⟨h, f, g, hrow, hd, hheads, ?_, ?_⟩
  · intro U hcard hp
    have hc := exits U U hcard hp (Subset.refl _)
    rw [Nat.mul_sub, mul_comm q 2] at hc
    have := Nat.mul_le_mul_left q hcard
    omega
  intro r S hSne hSproper
  have hnr : r ∉ S := fun hr => (mem_erase.mp (hSproper.1 hr)).1 rfl
  have hUproper : insert r S ≠ univ := by
    intro he
    apply hSproper.2
    rw [← he, erase_insert hnr]
  have hs := card_pos.mpr hSne
  have hsize := card_insert_of_not_mem hnr
  have hc := exits (insert r S) S (by omega) hUproper (subset_insert r S)
  rw [hsize,show S.card + 1 - 2 = S.card - 1 by omega,Nat.mul_sub,Nat.mul_one] at hc
  simp only [mem_insert,not_or,and_comm (a := _ ≠ r)] at hc
  have : q ≤ q*S.card := Nat.le_mul_of_pos_right q hs
  omega

#print axioms triple_center_slots
#print axioms triple_anchor

end
end FractionalCuts
