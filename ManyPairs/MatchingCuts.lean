import ManyPairs.CutWeight
import ManyPairs.RateCuts

/-!
# Cuts after a choice of links between cubic graphs

At a vertex of a cubic component, a change of side rules out one remaining cut edge.
For a cut between components, the selected links must supply two edges.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {C A : Finset E}

omit [Fintype V] in
theorem restricted_star_card (A : Finset E) (v : V) :
    (star (fun e : A => g e.val) v).card = (star g v ∩ A).card := by
  rw [← card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext e
  simp only [mem_image,mem_inter]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨by simpa [star] using hd, d.property⟩
  · rintro ⟨he,hA⟩
    exact ⟨⟨e,hA⟩,by simpa [star] using he,rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem restricted_boundary (A : Finset E) (f : V → Bool) :
    boundary (fun e : A => g e.val) f = ∑ e ∈ A, jump (f (g e).1) (f (g e).2) :=
  sum_coe_sort A fun e => jump (f (g e).1) (f (g e).2)

omit [Fintype V] in
/-- No cut of a cubic graph with no cuts of size one or two
has just one edge outside a specified star. -/
theorem cubic_off_star (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f : V → Bool, (∀ e ∈ C, f (g e).1 = f (g e).2) ∨
      3 ≤ ∑ e ∈ C, jump (f (g e).1) (f (g e).2))
    (v : V) (hd : (star g v ∩ C).card = 3) (f : V → Bool) :
    (∑ e ∈ C \ star g v, jump (f (g e).1) (f (g e).2)) ≠ 1 := by
  let y (e : E) : ℝ := if e ∈ C then 1 else 0
  have hcross (p : V → Bool) (S : Finset E) :
      (∑ e ∈ S, if p (g e).1 ≠ p (g e).2 then y e else 0) =
      ((∑ e ∈ S ∩ C, jump (p (g e).1) (p (g e).2) : ℕ) : ℝ) := by
    rw [← filter_mem_eq_inter,Nat.cast_sum,sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ C <;> by_cases hp : p (g e).1 = p (g e).2 <;> simp [h,hp,y,jump]
  have heq (p : V → Bool) : RailFold.cross g y p =
      ((∑ e ∈ C, jump (p (g e).1) (p (g e).2) : ℕ) : ℝ) := by
    simpa only [univ_inter] using hcross p univ
  let t := fun i => f i ^^ decide (i = v)
  intro h1
  have hp (p : V → Bool)
      (ho : ∀ e ∈ C \ star g v, p (g e).1 = f (g e).1 ∧ p (g e).2 = f (g e).2) :
      3 ≤ RailFold.cross g y p := by
    rw [heq]
    rcases hc p with h|h
    · have hz : (∑ e ∈ C \ star g v, jump (f (g e).1) (f (g e).2)) = 0 := by
        apply sum_eq_zero
        intro e he
        rw [← (ho e he).1,← (ho e he).2,h e (mem_sdiff.mp he).1]
        simp [jump]
      omega
    exact_mod_cast h
  have hpt : 3 ≤ RailFold.cross g y t := by
    apply hp t
    intro e he
    have hn := (mem_sdiff.mp he).2
    rw [CycleMidpoint.star_iff hl,not_or] at hn
    simp [t,hn.1,hn.2]
  have hf := hp f fun _ _ => ⟨rfl,rfl⟩
  have hstar : (∑ e ∈ star g v, y e) = 3 := by
    unfold y
    rw [← sum_filter,filter_mem_eq_inter,sum_const,hd]
    norm_num
  have h := cross_vertex_flip (g := g) (y := y) f v
  rw [hstar,hcross,show (univ \ star g v) ∩ C = C \ star g v by ext; simp [and_comm],h1] at h
  change RailFold.cross g y f + RailFold.cross g y t = _ at h
  push_cast at h
  linarith
#print axioms cubic_off_star


omit [Fintype V] in
private theorem three_not_in_star (f : V → Bool) (v : V)
    (hd : (star g v).card ≤ 4)
    (hcut : ∀ t, PathSubtour.Nonconstant t → 2 ≤ boundary g t)
    (hn : ∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y)
    (hs : (univ.filter fun a => f (g a).1 ≠ f (g a).2).card = 3) :
    ¬ (univ.filter fun a => f (g a).1 ≠ f (g a).2) ⊆ star g v := by
  intro hsub
  let t := fun x => f x ^^ decide (x = v)
  have ht : PathSubtour.Nonconstant t := by
    obtain ⟨x,y,hx,hy,hxy⟩ := hn
    exact ⟨x,y,by simpa [t,hx,hy] using hxy⟩
  have hf : boundary g f = 3 := by simpa [boundary,card_filter,jump,ne_eq,ite_not] using hs
  have h0 : (∑ e ∈ univ \ star g v, if f (g e).1 ≠ f (g e).2 then (1:ℝ) else 0) = 0 := by
    refine sum_eq_zero fun e he => if_neg fun h => ?_
    exact (mem_sdiff.mp he).2 (hsub (mem_filter.mpr ⟨mem_univ _,h⟩))
  have h := cross_vertex_flip (g := g) (y := fun _ => 1) f v
  have eq (p : V → Bool) : RailFold.cross g (fun _ => 1) p = (boundary g p : ℝ) := by
    simp [RailFold.cross,boundary,jump,ite_not]
  rw [eq,eq,h0,hf,sum_const,nsmul_eq_mul,mul_one] at h
  have h2 : (2 : ℝ) ≤ boundary g t := by exact_mod_cast hcut t ht
  have h4 : ((star g v).card : ℝ) ≤ 4 := by exact_mod_cast hd
  unfold t at h2
  push_cast at h
  linarith


omit [Fintype V] in
/-- Each cut of size two uses only links.
If two edges of a proper cut of size three meet, the third edge is a link. -/
theorem retained_cuts (hCA : C ⊆ A) (hdeg : ∀ v, (star g v).card ≤ 4)
    (hc : ∀ f : V → Bool, (∀ e ∈ C, f (g e).1 = f (g e).2) ∨
      3 ≤ ∑ e ∈ C, jump (f (g e).1) (f (g e).2))
    (hv : ∀ (v : V) (f : V → Bool),
      (∑ e ∈ C \ star g v, jump (f (g e).1) (f (g e).2)) ≠ 1)
    (hA : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ C, f (g e).1 = f (g e).2) → 2 ≤ ∑ e ∈ A, jump (f (g e).1) (f (g e).2)) :
    let G := fun e : A => g e.val
    let P := univ.filter fun e : A => e.val ∉ C
    (∀ f, PathSubtour.Nonconstant f → 2 ≤ boundary G f) ∧
    (∀ f, boundary G f = 2 → ∀ e, f (G e).1 ≠ f (G e).2 → e ∈ P) ∧
    (∀ (f : V → Bool) v (M : Finset ↥A), M ⊆ star G v → M.card = 2 →
      ∀ e, e ∉ M → (univ.filter fun a => f (G a).1 ≠ f (G a).2) = insert e M →
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) → e ∈ P) := by
  intro G P
  have hmin (f : V → Bool) (hn : PathSubtour.Nonconstant f) : 2 ≤ boundary G f := by
    rw [restricted_boundary]
    rcases hc f with h|h
    · exact hA f hn h
    exact le_trans (by decide : 2 ≤ 3)
      (h.trans (sum_le_sum_of_subset_of_nonneg hCA fun _ _ _ => Nat.zero_le _))
  refine ⟨hmin, ?_, ?_⟩
  · intro f he e he'
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro h
    rw [restricted_boundary] at he
    rcases hc f with h0|h3
    · exact he' (h0 _ h)
    have hle := h3.trans (sum_le_sum_of_subset_of_nonneg hCA fun _ _ _ => Nat.zero_le _)
    omega
  intro f v M hm hcard e he heq hd
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro h
  have hmax : (star G v).card ≤ 4 := by
    rw [restricted_star_card]
    exact (card_le_card inter_subset_left).trans (hdeg v)
  have hoff : e ∉ star G v := by
    intro hes
    apply three_not_in_star f v hmax hmin hd
      (by rw [heq,card_insert_of_not_mem he,hcard])
    rw [heq]
    exact insert_subset hes hm
  apply hv v f
  have hne : e.val ∉ star g v := by
    intro hg'
    exact hoff (by simpa [star,G] using hg')
  rw [sum_eq_single_of_mem e.val (mem_sdiff.mpr ⟨h,hne⟩)]
  · have hec : e ∈ univ.filter fun a => f (G a).1 ≠ f (G a).2 := by
      rw [heq]
      exact mem_insert_self _ _
    exact if_neg (mem_filter.mp hec).2
  · intro d hd' hde
    refine if_pos ?_
    by_contra hne'
    let j : A := ⟨d,hCA (mem_sdiff.mp hd').1⟩
    have hmem : j ∈ univ.filter fun a => f (G a).1 ≠ f (G a).2 :=
      mem_filter.mpr ⟨mem_univ _,hne'⟩
    rw [heq] at hmem
    have hstar := hm ((mem_insert.mp hmem).resolve_left (fun h' => hde (congrArg Subtype.val h')))
    exact (mem_sdiff.mp hd').2 (by simpa [star,G,j] using hstar)

#print axioms retained_cuts

end
end RailBridge.Paired
