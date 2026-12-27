import LinkPaths.Assignments
import LinkPaths.Routes

/-!
# Connections on the paths

A row that uses a path reaches all its cities.
A city that misses the row can use one incident edge.
Its other end is an original city or a new city on an active path.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V W E A : Type} [Fintype A] [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq W]
    {g : E → V × V} {h : A → (V ⊕ W) × (V ⊕ W)} {l : A → E}
    {z : A → Fin 3} {m : W → Fin 3} [DecidableEq A]
    {p : Fin 6 → E → Bool} {Z : Fin 6 × Bool → Finset E}

def Turns.restored (M : Turns h z m) (l : A → E)
    (p : Fin 6 → E → Bool) (Z : Fin 6 × Bool → Finset E) (j : Fin 6 × Bool) : Finset A :=
  (univ.filter fun a => l a ∈ Z j) ∪ M.repairs (fun i => p i ∘ l) j

theorem Routes.connected (H : Routes g h l) (M : Turns h z m)
    (fixed : ∀ w a, a ∈ star h (.inr w) → ∀ j, z a ≠ (slot j).1 →
      p j (l a) = decide (z a = (slot j).1 + 1)) (j : Fin 6 × Bool)
    (ho : Connected g (color (p j.1) j.2 ∪ Z j)) :
    Connected h (color (p j.1 ∘ l) j.2 ∪ M.restored l p Z j) := by
  intro f hf
  have hp (e) (he : e ∈ color (p j.1) j.2 ∪ Z j) :=
    H.path e f fun a ha => hf a (by
      rcases mem_union.mp he with he|he
      · exact mem_union_left _ (by simpa [color,ha] using he)
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha.symm ▸ he⟩)))
  have hv (v u : V) : f (.inl v) = f (.inl u) :=
    ho (fun v => f (.inl v)) (fun e he => (hp e he).1) v u
  have hw (w) (hn : ¬ Misses h (fun i => p i ∘ l) w j) :
      ∃ v, f (.inl v) = f (.inr w) := by
    unfold Misses at hn
    push_neg at hn
    obtain ⟨a,ha,hp'⟩ := hn
    exact ⟨_,(hp (l a) (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp'⟩))).2 w a ha rfl⟩
  have reach (u : V ⊕ W) : ∃ v, f (.inl v) = f u := by
    rcases u with v|w
    · exact ⟨v,rfl⟩
    by_cases hm : Misses h (fun i => p i ∘ l) w j
    · obtain ⟨a,ha,ha'⟩ := M.pays fixed hm
      have he := hf a (mem_union_right _ (mem_union_right _ ha'))
      obtain ⟨hn,hh⟩ := tip_edge (g := h) (v := Sum.inr w) (a := a)
        (by simpa [Paired.star,border] using ha)
      have ht : f (tip h (.inr w) a) = f (.inr w) := by
        rcases hh with h₁|h₁ <;> rw [h₁] at he
        · exact he.symm
        exact he
      have hs : a ∈ star h (tip h (.inr w) a) := by
        rcases hh with hh|hh <;> simp [Paired.star,hh,hn.symm]
      cases ht' : tip h (.inr w) a with
      | inl v => exact ⟨v,ht' ▸ ht⟩
      | inr v =>
        rw [ht'] at ht hs hn
        obtain ⟨u,hu⟩ := hw v fun hm' =>
          hn (congrArg Sum.inr (M.one_end fixed hm' hm hs ha rfl rfl))
        exact ⟨u,hu.trans ht⟩
    exact hw w hm
  intro u w
  obtain ⟨v,hv'⟩ := reach u
  obtain ⟨t,ht⟩ := reach w
  exact hv'.symm.trans ((hv v t).trans ht)

#print axioms Routes.connected

omit [Fintype E] in
theorem Turns.unchanged (M : Turns h z m) (l : A → E)
    (p : Fin 6 → E → Bool) (Z : Fin 6 × Bool → Finset E)
    {a} (ha : ∀ w, a ∉ star h (.inr w)) :
    copies (M.restored l p Z) a = copies Z (l a) := by
  have hn (j) : a ∉ M.repairs (fun i => p i ∘ l) j := by
    intro hh
    obtain ⟨w,_,h,_⟩ := M.chosen hh
    exact ha w h
  simp [copies,Turns.restored,hn]

/-- Replace links with zero repairs by paths.
The link classes control the repairs at the new cities.
A link outside the paths retains its original repair count. -/
theorem Repaired.route [Fintype V] [Fintype W] (R : Repaired g p Z)
    (H : Routes g h l) (M : Turns h z m)
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hl : ∀ a, (h a).1 ≠ (h a).2)
    (fixed : ∀ w a, a ∈ star h (.inr w) → ∀ j, z a ≠ (slot j).1 →
      p j (l a) = decide (z a = (slot j).1 + 1))
    (same : ∀ w a, a ∈ star h (.inr w) → ∀ i j, (slot i).1 = (slot j).1 → p i (l a) = p j (l a))
    (hz : ∀ w a, a ∈ star h (.inr w) → copies Z (l a) = 0) :
    Repaired h (fun j => p j ∘ l) (M.restored l p Z) := by
  refine ⟨fun j b => H.even hg hl (R.even j b),
    fun j => H.connected M fixed j (R.connected j),fun a => ?_⟩
  by_cases ha : ∃ w, a ∈ star h (.inr w)
  · obtain ⟨w,ha⟩ := ha
    have h₀ := hz w a ha
    rw [copies,← card_filter,card_eq_zero,filter_eq_empty_iff] at h₀
    have hn (j) : l a ∉ Z j := h₀ (mem_univ j)
    simpa [copies,Turns.restored,hn] using
      (M.once (p := fun j => p j ∘ l) fixed same a)
  rw [M.unchanged l p Z (not_exists.mp ha)]
  exact R.once _

#print axioms Turns.unchanged
#print axioms Repaired.route

end
end RailBridge.SixBlock
