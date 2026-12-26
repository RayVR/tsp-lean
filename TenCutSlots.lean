import TenCutBranch

/-!
# Slots for the heads at a child

A singleton has two ordinary slots. A large child reserves one slot
for an incoming edge from each port class. An edge set that needs
more slots than it sees at a child must contain all five ports of
one class there. The excess of twice the slot count over the number
of incidences is then at least three.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {r : V} {C X A : Finset V} {F T : Finset E}

def accepts (g : E → V × V) (z : V → Bool) (X : Finset V) (i : ℕ) (e : E) :=
  e ∈ contacts g X ∧ (X.card = 1 ∨ 2 ≤ i ∨
    e ∈ border g X ∧ (shade g z X e).toNat = i)

def slots (a : Finset V → ℕ → E → Prop) (F : Finset E) (X : Finset V) := by
  classical
  exact (range (2 * X.card)).filter fun i => ∃ e ∈ F, a X i e

def used (a : Finset V → ℕ → E → Prop) (F : Finset E) (X : Finset V) :=
  (slots a F X).card

def load (g : E → V × V) (F : Finset E) (X : Finset V) :=
  ∑ v ∈ X, (F ∩ star g v).card

def Child (g : E → V × V) (z : V → Bool) (r : V) (X : Finset V) :=
  X.card = 1 ∨ Relevant g z r X

variable {a : Finset V → ℕ → E → Prop}

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem in_slots {i : ℕ} : i ∈ slots a F X ↔
    i < 2 * X.card ∧ ∃ e ∈ F, a X i e := by
  classical
  simp only [slots,mem_filter,mem_range]

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem used_le (a : Finset V → ℕ → E → Prop) (F : Finset E) (X : Finset V) :
    used a F X ≤ 2 * X.card :=
  (card_le_card (show slots a F X ⊆ range (2 * X.card) from
    fun _ h => mem_range.mpr (in_slots.mp h).1)).trans_eq (card_range _)

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem full_slots (h : used a F X = 2 * X.card) :
    slots a F X = range (2 * X.card) := by
  exact eq_of_subset_of_card_le (fun _ hh => mem_range.mpr (in_slots.mp hh).1)
    (by rw [card_range,← h]; exact le_rfl)

theorem full_mixed (hx : Relevant g z r X) (h : used (accepts g z) F X = 2 * X.card) (b : Bool) :
    F ∩ border g X ≠ ports g z X b := by
  intro hb
  have hc := hx.1.1
  have ht : (!b).toNat < 2 * X.card := lt_of_le_of_lt (show (!b).toNat ≤ 1 by cases b <;> decide) (by omega)
  obtain ⟨_,e,he,_,hh|hh|⟨he',hs⟩⟩ := in_slots.mp
    (show (!b).toNat ∈ slots (accepts g z) F X by rw [full_slots h]; exact mem_range.mpr ht)
  · omega
  · cases b <;> simp at hh
  have : shade g z X e = b := (mem_filter.mp (show e ∈ ports g z X b from
    hb ▸ (mem_inter.mpr ⟨he,he'⟩ : e ∈ F ∩ border g X))).2
  rw [this] at hs
  cases b <;> contradiction

omit [Fintype V] in
theorem load_bounds (hg : Quartic g) (F : Finset E) (X : Finset V) :
    load g F X ≤ 4 * X.card ∧
      (load g F X = 4 * X.card → ∀ v ∈ X, star g v ⊆ F) := by
  have hp (v : V) (_ : v ∈ X) : (F ∩ star g v).card ≤ (star g v).card :=
    card_le_card inter_subset_right
  have he : ∑ v ∈ X, (star g v).card = 4 * X.card := by simp [hg.degree,mul_comm]
  rw [← he]
  refine ⟨sum_le_sum hp,fun h v hv => ?_⟩
  have := (sum_eq_sum_iff_of_le hp).mp h v hv
  have h' := eq_of_subset_of_card_le inter_subset_right this.ge
  exact inter_eq_right.mp h'

omit [Fintype V] in
private theorem missing_port (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : (F ∩ contacts g X).Nonempty)
    (h : used (accepts g z) F X ≠ 2 * X.card) :
    X.card ≠ 1 ∧ ∃ b, F ∩ border g X ⊆ ports g z X b ∧
      2 * X.card ≤ used (accepts g z) F X + 2 ∧
      (0 < (F ∩ border g X).card → 2 * X.card ≤ used (accepts g z) F X + 1) := by
  obtain ⟨e,he⟩ := hc
  obtain ⟨he,ht⟩ := mem_inter.mp he
  have hd : ¬range (2 * X.card) ⊆ slots (accepts g z) F X := by
    intro hh
    have : 2 * X.card ≤ used (accepts g z) F X := by simpa [used] using card_le_card hh
    exact h (le_antisymm (used_le _ _ _) this)
  obtain ⟨i,hi,hm⟩ := not_subset.mp hd
  have hi := mem_range.mp hi
  have hn (h' : X.card = 1 ∨ 2 ≤ i) : False :=
    hm (in_slots.mpr ⟨hi,e,he,ht,by tauto⟩)
  have h₁ : X.card ≠ 1 := fun h' => hn (.inl h')
  have h₂ : i < 2 := lt_of_not_ge (fun h' => hn (.inr h'))
  obtain ⟨a,ha⟩ : ∃ a : Bool, a.toNat = i := by
    interval_cases i
    · exact ⟨false,rfl⟩
    exact ⟨true,rfl⟩
  have hsub : F ∩ border g X ⊆ ports g z X (!a) := by
    intro f hf
    obtain ⟨hf,hb⟩ := mem_inter.mp hf
    refine mem_filter.mpr ⟨hb,?_⟩
    have hh : shade g z X f ≠ a := by
      intro h'
      have hc' : f ∈ contacts g X := (contacts_eq hl X).symm ▸ mem_union_right _ hb
      exact hm (in_slots.mpr ⟨hi,f,hf,hc',.inr (.inr ⟨hb,h' ▸ ha⟩)⟩)
    cases hs : shade g z X f <;> cases a <;> simp_all only [Bool.not_true,Bool.not_false,
      ne_eq, not_true_eq_false,not_false_eq_true]
  refine ⟨h₁,!a,hsub,?_,?_⟩
  · have hs : range (2 * X.card) ⊆ slots (accepts g z) F X ∪ range 2 := by
      intro j hj
      by_cases h2 : 2 ≤ j
      · exact mem_union_left _ (in_slots.mpr ⟨mem_range.mp hj,e,he,ht,.inr (.inl h2)⟩)
      exact mem_union_right _ (mem_range.mpr (by omega))
    simpa only [card_range,used] using (card_le_card hs).trans (card_union_le _ _)
  intro hp
  obtain ⟨f,hf⟩ := card_pos.mp hp
  have hf' := (mem_filter.mp (hsub hf)).2
  obtain ⟨hf,hb⟩ := mem_inter.mp hf
  have hc' : f ∈ contacts g X := (contacts_eq hl X).symm ▸ mem_union_right _ hb
  have hs : range (2 * X.card) ⊆ insert i (slots (accepts g z) F X) := by
    intro j hj
    by_cases hji : j = i
    · exact mem_insert.mpr (.inl hji)
    refine mem_insert.mpr (.inr (in_slots.mpr ⟨mem_range.mp hj,f,hf,hc',.inr ?_⟩))
    by_cases h2 : 2 ≤ j
    · exact .inl h2
    refine .inr ⟨hb,?_⟩
    rw [hf']
    cases a <;> simp at ha ⊢ <;> omega
  simpa only [card_range,used] using (card_le_card hs).trans (card_insert_le _ _)

/-- The equalities in the load bound and the only loss in the slot count. -/
theorem child_slots (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Child g z r X) (F : Finset E) :
    load g F X ≤ 2 * used (accepts g z) F X ∧
    (load g F X = 2 * used (accepts g z) F X →
      ∀ v ∈ X, star g v ⊆ F ∨ Disjoint (star g v) F) ∧
    (used (accepts g z) F X = 2 * X.card ∨ (F ∩ contacts g X).card ≤ used (accepts g z) F X ∨
      (Relevant g z r X ∧ load g F X + 3 ≤ 2 * used (accepts g z) F X ∧
        ∃ b, F ∩ border g X = ports g z X b)) := by
  by_cases hf : used (accepts g z) F X = 2 * X.card
  · obtain ⟨h₁,h₂⟩ := load_bounds hg F X
    refine ⟨by omega,fun h v hv => .inl (h₂ (by omega) v hv),.inl hf⟩
  by_cases ht : (F ∩ contacts g X).Nonempty
  · obtain ⟨hn,b,hs,hu,hu'⟩ := missing_port hl ht hf
    have hr := hx.resolve_left hn
    have hc := card_le_card hs
    rw [hr.2.2] at hc
    have hcut := hr.1.2.2
    have hi := paid_counts hg hl X
    have hs' : (F ∩ inside g X).card ≤ (inside g X).card := card_le_card inter_subset_right
    have he : load g F X = (F ∩ border g X).card + 2 * (F ∩ inside g X).card :=
      CycleMidpoint.shore_degrees hl F X
    have hn' : (F ∩ contacts g X).card ≤ (F ∩ inside g X).card + (F ∩ border g X).card := by
      rw [contacts_eq hl,inter_union_distrib_left]
      exact card_union_le _ _
    have hsl : load g F X + 3 ≤ 2 * used (accepts g z) F X := by
      by_cases h : 0 < (F ∩ border g X).card
      · have := hu' h
        omega
      omega
    refine ⟨by omega,fun h => by omega,.inr ?_⟩
    by_cases h : (F ∩ contacts g X).card ≤ used (accepts g z) F X
    · exact .inl h
    refine .inr ⟨hr,hsl,b,eq_of_subset_of_card_le hs ?_⟩
    rw [hr.2.2]
    have := hu' (by omega)
    omega
  rw [not_nonempty_iff_eq_empty] at ht
  have hd (v) (hv : v ∈ X) : Disjoint (star g v) F := by
    refine disjoint_left.mpr fun e he he' => ?_
    have hm : e ∈ F ∩ contacts g X :=
      mem_inter.mpr ⟨he',mem_biUnion.mpr ⟨v,hv,he⟩⟩
    simp [ht] at hm
  have hzero : load g F X = 0 :=
    sum_eq_zero fun v hv => card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hd v hv).symm)
  exact ⟨by omega,fun _ v hv => .inr (hd _ hv),.inr (.inl (by simp [ht]))⟩

#print axioms child_slots

end
end RailBridge.Paired.Ten
