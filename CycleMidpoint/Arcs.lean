import CycleMidpoint.Packing

/-!
# The two arcs between two vertices of a cycle
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}

/-- The edge set has the indicated two odd ends. -/
def Ends (g : E → V × V) (A : Finset E) (v w : V) : Prop :=
  ∀ f : V → ZMod 2, (∑ e ∈ A, (f (g e).1 + f (g e).2)) = f v + f w

section
omit [Fintype V] [Fintype E] [DecidableEq E]

theorem Circuit.constant {I : Type} (hc : Circuit g A) (u : V → I)
    (hu : ∀ e ∈ A, u (g e).1 = u (g e).2)
    (hv : v ∈ vertices g A) (hw : w ∈ vertices g A) : u v = u w := by
  classical
  have pick {a} (h : a ∈ vertices g A) : ∃ e ∈ A, u (g e).1 = u a := by
    rcases mem_union.mp h with hm | hm
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hm
      exact ⟨e, he, rfl⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hm
      exact ⟨e, he, hu _ he⟩
  obtain ⟨e, he, hve⟩ := pick hv
  obtain ⟨d, hd, hwd⟩ := pick hw
  let S := A.filter fun e => u (g e).1 = u v
  have hs : EvenState g S := by
    intro f
    unfold S
    rw [sum_filter]
    refine Eq.trans ?_ (hc.even (fun a => if u a = u v then f a else 0))
    refine sum_congr rfl fun k hk => ?_
    simp only [hu _ hk]
    split <;> simp
  have heq := hc.minimal S (filter_subset _ _) ⟨e, mem_filter.mpr ⟨he, hve⟩⟩ hs
  exact (mem_filter.mp (show d ∈ S by rwa [heq])).2.symm.trans hwd

omit [DecidableEq V] in
theorem Ends.symm (h : Ends g A v w) : Ends g A w v :=
  fun f => (h f).trans (add_comm _ _)

omit [DecidableEq V] in
theorem Ends.nonempty (h : Ends g A v w) (hne : v ≠ w) : A.Nonempty := by
  classical
  by_contra hn
  have hp := h (fun t => if t = w then 1 else 0)
  simp [not_nonempty_iff_eq_empty.mp hn, hne] at hp

end


omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem Ends.rest (h : Ends g B v w) (hs : B ⊆ A) (he : EvenState g A) :
    Ends g (A \ B) v w := by
  intro f
  have heq := sum_sdiff hs (f := fun e => f (g e).1 + f (g e).2)
  rw [he f, h f] at heq
  exact (eq_neg_of_add_eq_zero_left heq).trans (CharTwo.neg_eq _)

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem Ends.join (h : Ends g A v w) (k : Ends g B v w) (hd : Disjoint A B) :
    EvenState g (A ∪ B) := by
  intro f
  rw [sum_union hd, h f, k f, CharTwo.add_self_eq_zero]

theorem Circuit.arc (hc : Circuit g A) (hv : v ∈ vertices g A) (hw : w ∈ vertices g A) :
    ∃ B ⊆ A, Ends g B v w := by
  let z : V → ZMod 2 := fun t => (if t = v then 1 else 0) + (if t = w then 1 else 0)
  have hz (u : V → ZMod 2) : (∑ t, z t * u t) = u v + u w := by
    simp [z, add_mul, sum_add_distrib]
  obtain ⟨x, hx, hx'⟩ := marked_boundary (g := g) Aᶜ z (by
    intro u h
    have heq := hc.constant u (fun e he => sub_eq_zero.mp (h e (by simpa using he))) hv hw
    rw [hz, heq, CharTwo.add_self_eq_zero])
  refine ⟨selected x, ?_, ?_⟩
  · intro e he
    exact by_contra fun h => (mem_filter.mp he).2 (hx e (mem_compl.mpr h))
  · intro f
    rw [← hz, ← hx', selected, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    generalize x e = a
    fin_cases a <;> simp [Binary.diff, CharTwo.sub_eq_add]

omit [Fintype V] in
theorem Ends.parity (h : Ends g A v w) (u : V) :
    ((A ∩ star g u).card : ZMod 2) =
      (if v = u then 1 else 0) + (if w = u then 1 else 0) := by
  rw [← h (fun t => if t = u then 1 else 0)]
  simp only [Paired.star, inter_filter, inter_univ, ← sum_boole]
  refine sum_congr rfl (fun e _ => ?_)
  by_cases h₁ : (g e).1 = u <;> by_cases h₂ : (g e).2 = u <;> simp [h₁, h₂]
  decide

omit [Fintype V] in
theorem Ends.first (h : Ends g A v w) (hne : v ≠ w) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    v ∈ vertices g A := by
  rw [vertex_iff hl]
  by_contra h0
  have hp := h.parity v
  simp [not_nonempty_iff_eq_empty.mp h0, hne.symm] at hp

omit [Fintype V] in
theorem Ends.internal (h : Ends g A v w) {u : V} (hv : u ≠ v) (hw : u ≠ w) :
    Even (A ∩ star g u).card := by
  have hp := h.parity u
  simp only [if_neg hv.symm, if_neg hw.symm, add_zero] at hp
  exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp hp)

theorem Ends.interior_degree (h : Ends g B v w) (hc : Circuit g A)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : B ⊆ A)
    {u : V} (hu : u ∈ vertices g B) (hv : u ≠ v) (hw : u ≠ w) :
    (B ∩ star g u).card = 2 := by
  have hp := card_pos.mpr ((vertex_iff hl).mp hu)
  have he := Nat.even_iff.mp (h.internal hv hw)
  have hle := card_le_card (inter_subset_inter hb (Subset.refl (star g u)))
  rw [hc.degree hl (vertices_mono hb hu)] at hle
  omega

theorem Ends.first_degree (h : Ends g B v w) (hc : Circuit g A)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : B ⊆ A) (hne : v ≠ w) :
    (B ∩ star g v).card = 1 := by
  have hp := h.parity v
  simp [hne.symm] at hp
  have hle := card_le_card (inter_subset_inter hb (Subset.refl (star g v)))
  rw [hc.degree hl (vertices_mono hb (h.first hne hl))] at hle
  interval_cases (B ∩ star g v).card <;> norm_num at hp ⊢
  exact (by decide : (2 : ZMod 2) ≠ 1) hp

theorem Circuit.even_arc (h : Circuit g A) (hv : v ∈ vertices g A)
    (hw : w ∈ vertices g A) (ho : A.card % 2 = 1) :
    ∃ B ⊆ A, Ends g B v w ∧ B.card % 2 = 0 := by
  obtain ⟨B, hb, he⟩ := h.arc hv hw
  by_cases hB : B.card % 2 = 0
  · exact ⟨B, hb, he, hB⟩
  · exact ⟨A \ B, sdiff_subset, he.rest hb h.even, by
      have := card_sdiff_add_card_eq_card hb
      omega⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem Maximum.switch_arcs {X Y : Finset E} (h : Maximum g P)
    (ha : A ∈ P) (hb : B ∈ P) (hne : A ≠ B)
    (hv : v ≠ w) (hx : X ⊆ A) (hy : Y ⊆ B) (ex : Ends g X v w) (ey : Ends g Y v w) :
    ∃ Q, Maximum g Q ∧ X ∪ Y ∈ Q ∧
      (∀ ⦃C⦄, C ∈ P → C ≠ A → C ≠ B → C ∈ Q) ∧ (A \ X) ∪ (B \ Y) ∈ Q ∧
      ∀ f : Finset E → ℕ, (∑ Z ∈ Q, f Z) + (f A + f B) =
        (∑ Z ∈ P, f Z) + (f (X ∪ Y) + f ((A \ X) ∪ (B \ Y))) := by
  have hab := h.separate ha hb hne
  have hrx := ex.rest hx (h.even ha)
  have hry := ey.rest hy (h.even hb)
  have hd : Disjoint (X ∪ Y) ((A \ X) ∪ (B \ Y)) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨disjoint_sdiff, (hab.mono_left hx).mono_right sdiff_subset⟩,
       disjoint_union_right.mpr ⟨(hab.symm.mono_left hy).mono_right sdiff_subset, disjoint_sdiff⟩⟩
  have hp := h.replace ha hb hne ((ex.nonempty hv).mono subset_union_left)
    ((hrx.nonempty hv).mono subset_union_left)
    (ex.join ey ((hab.mono_left hx).mono_right hy))
    (hrx.join hry ((hab.mono_left sdiff_subset).mono_right sdiff_subset)) hd
    (union_subset (union_subset_union hx hy) (union_subset_union sdiff_subset sdiff_subset))
  refine ⟨_, hp.1, mem_insert_self _ _, ?_, mem_insert_of_mem (mem_insert_self _ _), hp.2⟩
  exact fun _ hc hca hcb =>
    mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hca, hc⟩⟩))

end CycleMidpoint
