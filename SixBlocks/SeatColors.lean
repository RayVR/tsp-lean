import SixBlocks.Chips

/-!
# The colors from the matched seats
-/

namespace RailBridge.SixBlock
open Finset Paired PairRank
open Uniform hiding tip
noncomputable section

open Chip

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V} {x : E → Bool}
    {F : Finset (Finset (Chip V E))} {a : Finset (Chip V E)} {v : V} {e : E}

/-- Recover the two colors from a perfect matching. -/
theorem two_at_each (hp : Partners adjacent (board g S x)) :
    ∃ y : E → Bool, (∀ e ∈ border g S, y e = x e) ∧
      ∀ v ∈ S, (star g v ∩ color y true).card = 2 := by
  classical
  obtain ⟨f,hf⟩ := hp
  have h₁ (v) (hv : v ∈ S) (i : Bool) :
      ∃ e, e ∈ star g v ∧ (e ∈ inside g S ∨ x e = true) ∧
        f (seat v i) = tip v e ∧ f (tip v e) = seat v i := by
    have h := hf (seat v i) (seat_mem.mpr hv)
    cases he : f (seat v i) with
    | seat => rw [he] at h; exact False.elim h.2.2
    | tip w e =>
      rw [he] at h
      have : v = w := h.2.2
      subst w
      exact ⟨e,(tip_mem.mp h.1).2.1,(tip_mem.mp h.1).2.2,rfl,h.2.1⟩
  let y e := if e ∈ border g S then x e else decide (f (tip (g e).1 e) ≠ tip (g e).2 e)
  have hs (v) (hv : v ∈ S) (e) (he : e ∈ star g v) :
      y e = true ↔ ∃ i, f (seat v i) = tip v e := by
    have hco : e ∈ contacts g S := mem_biUnion.mpr ⟨v,hv,he⟩
    have he' := star_ends.mp he
    have hw (w) (hw : w ∈ S) (hw' : e ∈ star g w) (hn : v ≠ w) : e ∈ inside g S := by
      have hh := (star_ends.mp hw').2
      apply mem_inside.mpr
      rcases he'.2 with h|h <;> rcases hh with j|j
      · exact (hn (h.symm.trans j)).elim
      · rw [h,j];exact ⟨hv,hw⟩
      · rw [h,j];exact ⟨hw,hv⟩
      exact (hn (h.symm.trans j)).elim
    have hnb (hb : e ∉ border g S) : e ∈ inside g S := by
      have := (mem_contacts.mp hco).2
      simp only [mem_border,not_not] at hb
      exact mem_inside.mpr (by tauto)
    constructor
    · intro hy
      have ht : tip v e ∈ board g S x := by
        refine tip_mem.mpr ⟨hv,he,?_⟩
        by_cases hb : e ∈ border g S
        · exact Or.inr (by simpa only [y,if_pos hb] using hy)
        exact Or.inl (hnb hb)
      obtain ⟨hc,hinv,had⟩ := hf _ ht
      cases h : f (tip v e) with
      | seat w i =>
        rw [h] at had hinv
        have : v = w := had
        subst w
        exact ⟨i,hinv⟩
      | tip w j =>
        rw [h] at hc hinv had
        obtain ⟨hn,rfl⟩ := show v ≠ w ∧ e = j from had
        have hi := hw w (tip_mem.mp hc).1 (tip_mem.mp hc).2.1 hn
        have hb : e ∉ border g S := fun h =>
          mem_border.mp h (iff_of_true (mem_inside.mp hi).1 (mem_inside.mp hi).2)
        simp only [y,if_neg hb,decide_eq_true_eq] at hy
        have hw' := (star_ends.mp (tip_mem.mp hc).2.1).2
        rcases he'.2 with h₁|h₁ <;> rcases hw' with h₂|h₂
        · exact (hn (h₁.symm.trans h₂)).elim
        · exact (hy (by rw [h₁,h₂,h])).elim
        · exact (hy (by rw [h₁,h₂,hinv])).elim
        exact (hn (h₁.symm.trans h₂)).elim
    rintro ⟨i,hi⟩
    obtain ⟨a,_,hd,ha,hf'⟩ := h₁ v hv i
    have := (Chip.tip.inj (ha.symm.trans hi)).2
    subst a
    by_cases hb : e ∈ border g S
    · simp only [y,if_pos hb]
      exact hd.resolve_left (fun h => mem_border.mp hb (iff_of_true (mem_inside.mp h).1 (mem_inside.mp h).2))
    simp only [y,if_neg hb,decide_eq_true_eq]
    intro h
    rcases he'.2 with h'|h'
    · rw [h',hf'] at h
      contradiction
    have hp := hf _ (tip_mem.mpr ⟨(mem_inside.mp (hnb hb)).1,star_ends.mpr ⟨he'.1,Or.inl rfl⟩,
      Or.inl (hnb hb)⟩)
    rw [h,h',hf'] at hp
    cases hp.2.1
  refine ⟨y,fun e he => if_pos he,fun v hv => ?_⟩
  choose p hstar _hx hseat htip using h₁ v hv
  have hi : Function.Injective p := by
    intro i j hij
    have h : (seat v i : Chip V E) = seat v j := by rw [← htip i,← htip j,hij]
    exact (Chip.seat.inj h).2
  have hu : star g v ∩ color y true = univ.image p := by
    ext e
    rw [mem_inter,mem_image]
    simp only [color,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨he,hy⟩
      obtain ⟨i,hh⟩ := (hs v hv e he).mp hy
      exact ⟨i,(Chip.tip.inj ((hseat i).symm.trans hh)).2⟩
    rintro ⟨i,rfl⟩
    exact ⟨hstar i,(hs v hv _ (hstar i)).mpr ⟨i,hseat i⟩⟩
  rw [hu,card_image_of_injective _ hi,card_univ,Fintype.card_bool]

#print axioms two_at_each

end
end RailBridge.SixBlock
