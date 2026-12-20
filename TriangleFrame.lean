import PortCuts
import TriangleDistinct
import TriangleThreeCut

/-!
# Port frame on triangle darts

One matching marks one dart in each triangle.
The matchings of the cover satisfy the port conditions on all darts.
Each marked dart has a maximum of three darts in its triangle.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3*k) → Finset I}

omit [DecidableEq I] [Nonempty I] in
private theorem out_injOn (v : I × Bool → I × Bool) (f : I × Bool → Bool) :
    Set.InjOn Prod.fst (Ports.out univ v (fun p => (p.1, !p.2)) f : Set (I × Bool)) := by
  intro p hp q hq he
  simp only [mem_coe, Ports.out, mem_filter, mem_univ, true_and] at hp hq
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  dsimp only at he
  subst he
  cases a <;> cases b <;> simp_all

omit [Nonempty I] in
private theorem out_image_fst (v : I × Bool → I × Bool) (f : I × Bool → Bool) :
    (Ports.out univ v (fun p => (p.1, !p.2)) f).image Prod.fst =
      univ.filter fun i => f (v (i, false)) ≠ f (v (i, true)) := by
  ext i
  simp only [Ports.out, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i', b⟩, ⟨h1, h2⟩, rfl⟩
    cases b <;> simp_all
  · intro hne
    cases h0 : f (v (i, false))
    · refine ⟨(i, true), ⟨?_, by simpa using h0⟩, rfl⟩
      cases h1 : f (v (i, true)) <;> simp_all
    · refine ⟨(i, false), ⟨h0, ?_⟩, rfl⟩
      cases h1 : f (v (i, true)) <;> simp_all

omit [Nonempty I] in
private theorem out_card (v : I × Bool → I × Bool) (f : I × Bool → Bool) :
    (Ports.out univ v (fun p => (p.1, !p.2)) f).card =
      (univ.filter fun i => f (v (i, false)) ≠ f (v (i, true))).card := by
  rw [← out_image_fst v f, card_image_of_injOn (out_injOn v f)]

omit [Nonempty I] in
private theorem out_sdiff_card (v : I × Bool → I × Bool) (f : I × Bool → Bool) (E : Finset I) :
    (Ports.out univ v (fun p => (p.1, !p.2)) f \
        (univ.filter fun p : I × Bool => p.1 ∈ E)).card =
      ((univ.filter fun i => f (v (i, false)) ≠ f (v (i, true))).filter fun i => i ∉ E).card := by
  have himg :
      (Ports.out univ v (fun p => (p.1, !p.2)) f \
          (univ.filter fun p : I × Bool => p.1 ∈ E)).image Prod.fst =
        (univ.filter fun i => f (v (i, false)) ≠ f (v (i, true))).filter fun i => i ∉ E := by
    ext i
    simp only [mem_image, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨hp, hnp⟩, rfl⟩
      have hi : p.1 ∈ (Ports.out univ v (fun p => (p.1, !p.2)) f).image Prod.fst :=
        mem_image_of_mem Prod.fst hp
      rw [out_image_fst] at hi
      exact ⟨(mem_filter.mp hi).2, hnp⟩
    · rintro ⟨hne, hni⟩
      have hi : i ∈ (Ports.out univ v (fun p => (p.1, !p.2)) f).image Prod.fst := by
        rw [out_image_fst]
        exact mem_filter.mpr ⟨mem_univ i, hne⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact ⟨p, ⟨hp, hni⟩, rfl⟩
  rw [← himg, card_image_of_injOn ((out_injOn v f).mono (coe_subset.mpr sdiff_subset))]

omit [Nonempty I] in
/-- A matching cover gives a port frame on the darts, and each fiber has a maximum of three darts. -/
theorem triangle_frame
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h2 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      2 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (j₀ : Fin (3*k)) :
    Ports.Frame univ (mark R (D j₀)) (fun p => (p.1, !p.2))
      (fun j => univ.filter fun p : I × Bool => p.1 ∈ D j) ∧
    (∀ u, (univ.filter fun p => mark R (D j₀) p = u).card ≤ 3) := by
  refine ⟨?_, ?_⟩
  · refine
      { closed := fun _ _ => mem_univ _
        inv := fun p _ => by
          rcases p with ⟨i, b⟩
          simp
        flip := fun j p _ => by simp
        touch := fun p _ => by
          have hpos : 0 < (univ.filter fun j => p.1 ∈ D j).card := by
            rw [hfreq p.1]
            exact hk
          obtain ⟨j, hj⟩ := card_pos.mp hpos
          exact ⟨j, mem_filter.mpr ⟨mem_univ p, (mem_filter.mp hj).2⟩⟩
        unique := fun j p _ q _ hp hq hv => by
          have hsp : Same R p (mark R (D j₀) p) := same_mark R (D j₀) p
          have hsq : Same R q (mark R (D j₀) p) := hv.symm ▸ same_mark R (D j₀) q
          have hsame : Same R p q := same_trans htri hsp (same_symm htri hsq)
          have hfst : p.1 = q.1 :=
            Matching.eq_of_same (hd j) hsame (mem_filter.mp hp).2 (mem_filter.mp hq).2
          exact same_fst hR htri hsame hfst
        wide := fun f hvar => by
          let c : I × Bool → Bool := fun p => f (mark R (D j₀) p)
          have hc : ∀ p, c (R p) = c p := fun p =>
            congrArg f (mark_rotate htri (hd j₀) p)
          rcases hvar with ⟨p, _, q, _, hpq⟩
          rw [out_card]
          exact h2 c hc ⟨p, q, hpq⟩
        free := fun j f h1 => by
          let c : I × Bool → Bool := fun p => f (mark R (D j₀) p)
          have hc : ∀ p, c (R p) = c p := fun p =>
            congrArg f (mark_rotate htri (hd j₀) p)
          let S := univ.filter fun i => c (i, false) ≠ c (i, true)
          have hpar := matching_cut_parity (hd j) (fun p => (hc p).symm)
          change (S.card : ZMod 2) = ((S.filter fun i => i ∈ D j).card : ZMod 2) at hpar
          have hsplit : (S.filter fun i => i ∈ D j).card + (S.filter fun i => i ∉ D j).card =
              S.card := filter_card_add_filter_neg_card_eq_card _
          have hmod : ((S.filter fun i => i ∈ D j).card : ZMod 2) +
              ((S.filter fun i => i ∉ D j).card : ZMod 2) = (S.card : ZMod 2) := by
            rw [← Nat.cast_add, hsplit]
          rw [hpar] at hmod
          have hzero : ((S.filter fun i => i ∉ D j).card : ZMod 2) = 0 :=
            add_eq_left.mp hmod
          rw [out_sdiff_card] at h1
          change (S.filter fun i => i ∉ D j).card = 1 at h1
          rw [h1] at hzero
          simp at hzero
        triple := fun j f hsub h3 => by
          let c : I × Bool → Bool := fun p => f (mark R (D j₀) p)
          have hc : ∀ p, c (R p) = c p := fun p =>
            congrArg f (mark_rotate htri (hd j₀) p)
          rw [out_card] at h3
          change (univ.filter fun i => c (i, false) ≠ c (i, true)).card = 3 at h3
          have hs : ∀ i, c (i, false) ≠ c (i, true) → i ∈ D j := by
            intro i hi
            have him : i ∈ (Ports.out univ (mark R (D j₀)) (fun p => (p.1, !p.2)) f).image
                Prod.fst := by
              rw [out_image_fst]
              exact mem_filter.mpr ⟨mem_univ i, hi⟩
            obtain ⟨p, hp, rfl⟩ := mem_image.mp him
            exact (mem_filter.mp (hsub hp)).2
          have h4 := four_separated hd hfreq c hc (by omega) j hs
          omega }
  · intro u
    have hsub : (univ.filter fun p => mark R (D j₀) p = u) ⊆ {u, R u, R (R u)} := by
      intro p hp
      have hmu : mark R (D j₀) p = u := (mem_filter.mp hp).2
      have hsame : Same R u p := same_symm htri (hmu ▸ same_mark R (D j₀) p)
      rcases hsame with h | h | h <;> simp [h]
    exact (card_le_card hsub).trans
      ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))

#print axioms triangle_frame

end CutParityLaw.Triangles
