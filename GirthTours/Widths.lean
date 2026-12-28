import GirthTours.Density

/-!
# Edges that meet all short cycles

The graph after deletion controls growth. The degree and
expansion bounds refer to the original graph.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

variable {R P X : Finset E} {b m t : ℕ}

omit [Fintype V] in
theorem clean_inside (R : Finset E) (g : E → V × V) (A : Finset V) :
    (inside (fun e : {e // e ∉ R} => g e) A).card = (inside g A \ R).card := by
  have he : inside (fun e : {e // e ∉ R} => g e) A =
      (inside g A).subtype fun e => e ∉ R := by
    ext e
    simp [mem_inside]
  rw [he,card_subtype,sdiff_eq_filter]

omit [Fintype V] in
theorem clean_degree (R : Finset E) (g : E → V × V) (A : Finset V) (v : V) :
    let f (e : {e // e ∉ R}) := g e
    (inside f A ∩ border f {v}).card =
      ((inside g A ∩ border g {v}) \ R).card := by
  intro f
  have he : inside f A ∩ border f {v} =
      (inside g A ∩ border g {v}).subtype fun e => e ∉ R := by
    ext e
    simp [mem_inside,f]
  rw [he,card_subtype,sdiff_eq_filter]

omit [Fintype V] in
theorem lost_degree (hb : ∀ v, (R ∩ border g {v}).card ≤ b) (A : Finset V) (v : V) :
    let f (e : {e // e ∉ R}) := g e
    (inside g A ∩ border g {v}).card ≤ (inside f A ∩ border f {v}).card + b := by
  intro f
  rw [clean_degree R g A v]
  refine (card_sdiff_add_card_inter _ _).symm.le.trans (Nat.add_le_add_left ?_ _)
  refine le_trans (card_le_card ?_) (hb v)
  exact fun _ he => mem_inter.mpr ⟨(mem_inter.mp he).2,(mem_inter.mp (mem_inter.mp he).1).2⟩

omit [Fintype V] in
theorem inside_loss (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : ∀ v, (R ∩ border g {v}).card ≤ b) (A : Finset V) :
    2 * (inside g A).card ≤ 2 * (inside (fun e : {e // e ∉ R} => g e) A).card + A.card*b := by
  have hz {I : Type} [Fintype I] [DecidableEq I] (f : I → V × V) :
      inside f A ∩ border f A = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp he).1
    exact mem_border.mp (mem_inter.mp he).2 (iff_of_true h₁ h₂)
  let f (e : {e // e ∉ R}) := g e
  have hf (e) : (f e).1 ≠ (f e).2 := hl _
  have hs := sum_le_sum (s := A) fun v _ => lost_degree hb A v
  change (∑ v ∈ A, (inside g A ∩ border g {v}).card) ≤
    ∑ v ∈ A, ((inside f A ∩ border f {v}).card + b) at hs
  rw [sum_add_distrib,internal_sum hl (Subset.rfl : A ⊆ A),internal_sum hf (Subset.rfl : A ⊆ A)] at hs
  simpa only [sum_const,smul_eq_mul,hz,card_empty,add_zero] using hs

theorem sparse_width
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hb : ∀ v, (R ∩ border g {v}).card ≤ b)
    (hg : Girth (fun e : {e // e ∉ R} => g e) m) (hm : 3 ≤ m) (hbd : b ≤ d)
    (ht : 2*t + 2*m + m*b ≤ 2*d*m) (hr : 2*r < m)
    (ha : m ≤ A.card) (hs : A.card < (d-b) ^ r + 2 * (∑ j ∈ range r, (d-b) ^ j)) :
    2*t ≤ (border g A).card := by
  let f (e : {e // e ∉ R}) := g e
  have hf (e) : (f e).1 ≠ (f e).2 := hl _
  by_contra! hh
  let S := A.powerset.filter fun U => m ≤ U.card ∧ (border g U).card < 2*t
  have hA : A ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ha,hh⟩
  obtain ⟨U,hu,hmin⟩ := exists_min_image S Finset.card ⟨_,hA⟩
  obtain ⟨hu',ha',hc⟩ := mem_filter.mp hu
  have huA := mem_powerset.mp hu'
  have hlt : m < U.card := by
    by_contra! h
    have he := exact_length hf hg hm (le_antisymm h ha')
    have hv := volume hd U
    have hw := inside_loss hl hb U
    change 2 * (inside g U).card ≤ 2 * (inside f U).card + U.card*b at hw
    rw [le_antisymm h ha'] at hv hw
    omega
  have hi := minimum_shore hl hd hlt hc fun B hB h₁ h₂ =>
    hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hB.trans huA),h₁,h₂⟩)
  have hv (v) (hv' : v ∈ U) : d-b+1 ≤ (inside f U ∩ border f {v}).card := by
    have hp := hi v hv'
    have he : (inside g U ∩ border g {v}).card ≤ (inside f U ∩ border f {v}).card + b :=
      lost_degree hb U v
    omega
  apply (not_le_of_gt hs)
  refine le_trans ?_ (card_le_card huA)
  refine internal_growth hf (fun W _ h h' => hg _ (card_pos.mp (by omega)) h')
    (card_pos.mp (by omega)) hr ?_
  intro W hW
  have hw := sum_le_sum (s := W) fun v hv' => hv v (hW hv')
  rwa [internal_sum hf hW,sum_const,smul_eq_mul,mul_comm W.card] at hw

#print axioms sparse_width

/-- Below this order a shore with L or more cities must have
at least 2L(d-1) exits. -/
theorem shore_width (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hg : Girth g L) (hL : 3 ≤ L) (hd' : 2 ≤ d)
    (hr : 2 * r < L) (ha : L ≤ A.card)
    (hs : A.card < d ^ r + 2 * (∑ j ∈ range r, d ^ j)) :
    2 * L * (d - 1) ≤ (border g A).card := by
  have he : Girth (fun e : {e // e ∉ (∅ : Finset E)} => g e) L := by
    intro U hu hu'
    rw [clean_inside,sdiff_empty]
    exact hg U hu hu'
  have ht : 2 * (L * (d - 1)) + 2 * L + L * 0 ≤ 2 * d * L := by
    rw [mul_zero,add_zero,← mul_assoc,← Nat.mul_succ,show (d-1).succ = d by omega]
    exact le_of_eq (by ring)
  rw [mul_assoc]
  exact sparse_width hl hd (b := 0) (by simp) he hL (by omega) ht hr ha (by simpa using hs)

#print axioms shore_width

end
end RailBridge.GirthTours
