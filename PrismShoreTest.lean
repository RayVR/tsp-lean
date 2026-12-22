import PrismMasks

/-!
# Paths from the shore to the terminal

On each of the ten cuts, each color in the shore must have a path to a port.
For the seven other vertices, the isolation weight uses all agreement on a mark.
-/

namespace RailBridge.PrismStars
open Paired Finset Uniform

variable {I : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool} {a r : V}

noncomputable def absent {W B : Type} [DecidableEq W] [Fintype B] [DecidableEq B]
    (g : B → Option W × Option W) (q : I → ℝ) (y : I → B → Bool) (v : W) : ℝ :=
  ∑ t : I × Bool, if ∀ d ∈ star g (some v), y t.1 d ≠ t.2 then q t.1 else 0

private theorem passes_of_paths {y : E → Bool} (hy : Parity graph y)
    (hn : cutState (y ∘ edges none) ≠ 0)
    (hc : ∀ v, v ≠ a → ∀ c, (∃ d ∈ star graph (some v), y d = c) →
      (paths (interior graph r) (color y c) univ).r v a) : passes y := by
  intro k c hf v hv j hj
  have hlabel (u) (hu : ∃ d ∈ star graph (some u), y d = c) :
      label k (some u) = label k (some a) := by
    by_cases h : u = a
    · rw [h]
    refine hc u h c hu (fun w => label k (some w)) ?_
    intro d hd
    have he := hf d (mem_filter.mp (mem_inter.mp hd).1).2
    rcases hg : graph d with ⟨_|i,_|l⟩ <;> simp only [Paired.interior,hg] at he ⊢
    exact he
  obtain ⟨d,hd⟩ := card_pos.mp
    (show 0 < (color y c ∩ star graph none).card by rw [ports.two_of_split hy hn]; decide)
  obtain ⟨hcol,hroot⟩ := mem_inter.mp hd
  obtain ⟨w,hw⟩ := (show ∀ e ∈ star graph none, ∃ w, graph e = (none,some w)
    by decide +kernel) d hroot
  have hd' := (mem_filter.mp hcol).2
  have hz := hf d hd'
  rw [hw] at hz
  have h₁ := hlabel w ⟨d,by simp [Paired.star,hw],hd'⟩
  have h₂ := hlabel v ⟨_,member v j,hj⟩
  have h : label k (some v) = false := h₂.trans (h₁.symm.trans hz.symm)
  simp [label,hv] at h

theorem passes_of_rank (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, Parity graph (x i))
    (hr : EdgeRank (interior graph r) p x)
    (h0 : (∑ i, if cutState (x i ∘ edges none) = 0 then p i else 0) = 0)
    (hs : ∀ v, v ≠ a → absent graph p x v = 1/3) (i : I) (hi : 0 < p i) :
    passes (x i) := by
  have hh : ColorRank (Paired.interior graph r) p x :=
    (edge_iff_color_at_limit (x := x) quartic hp a r hs).mp hr
  have hpath := ((color_rank_on_terminals (g := graph) (x := x) r (singleton_nonempty a) hp
    (fun u hu => hs u (by simpa using hu))).mp hh).1 i hi
  apply passes_of_paths (a := a) (r := r) (hx i)
  · intro hz
    have h := single_le_sum (s := univ)
      (f := fun j => if cutState (x j ∘ edges none) = 0 then p j else 0)
      (fun j _ => by by_cases h : cutState (x j ∘ edges none) = 0 <;> simp [h,hp j]) (mem_univ i)
    rw [h0] at h
    simp only [hz,if_true] at h
    exact (not_lt.mpr h) hi
  · intro u hu c hc
    obtain ⟨w,hw,hw'⟩ := hpath u (by simpa using hu) c hc
    rwa [mem_singleton.mp hw] at hw'

theorem hits_le_one (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hd : ∀ v, sep p x (left v) (right v) = 2/3)
    (hs : ∀ v, v ≠ a → absent graph p x v = 1/3)
    (i : I) (hi : 0 < p i) : (hits (x i)).card ≤ 1 := by
  suffices hits (x i) ⊆ {a} by simpa using card_le_card this
  intro v hv
  by_contra hn
  have h := hs v (by simpa using hn)
  unfold absent at h
  rw [missing_color_sum (p := p) (x := x) v (marks v).1] at h
  have hmono : (∑ j, if mono (x j) v then p j else 0) = 1/3 := by
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h
    by_cases z : mono (x j) v
    · rw [if_pos z,if_pos ((mono_iff _ _).mp z)]
    · rw [if_neg z,if_neg (mt (mono_iff _ _).mpr z)]
  have hsum : (∑ j, if mono (x j) v then p j else 0) + sep p x (left v) (right v) < ∑ j, p j := by
    unfold sep rate
    rw [← sum_add_distrib]
    apply sum_lt_sum
    · intro j _
      split
      · next h => simp [diff,(mono_iff _ _).mp h _ (marks v).2.1]
      · unfold diff
        split <;> simp [hp j]
    · obtain ⟨he,hf⟩ := (mem_filter.mp hv).2
      exact ⟨i,mem_univ _,by simp [hf,diff,he,hi]⟩
  linarith [hd v]

#print axioms passes_of_rank
#print axioms hits_le_one

end RailBridge.PrismStars
