import RootIntersection
import TerminalJoin
import RegularGraphPoint

/-!
# A parity correction after root deletion

Delete the root of a quartic graph. Each odd cut of the remaining graph has
three or more edges. A distribution of joins corrects all degree parities
at a mean cost of one third of the total cost.
-/

namespace RailBridge.Paired
open Finset FractionalCuts
noncomputable section

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {g : E → Option V × Option V}

omit [Fintype V] in
/-- A cut of odd size has at least three edges after deletion of the root.
Put the root on each side in turn and add the two inequalities. -/
theorem odd_cut_three (hg : Quartic g) (f : Option V → Bool)
    (ho : Odd (boundary (fun e : ↥(univ \ star g none) => g e.val) f)) :
    3 ≤ boundary (fun e : ↥(univ \ star g none) => g e.val) f := by
  let D := univ \ star g none
  let h := fun v => if v = none then !(f v) else f v
  have hi (e : E) (he : e ∈ D) :
      jump (h (g e).1) (h (g e).2) = jump (f (g e).1) (f (g e).2) := by
    rcases hd : g e with ⟨_|a,_|b⟩ <;> simp [D,star,hd] at he <;> simp [h,jump]
  have hr (e : E) (he : e ∈ star g none) :
      jump (f (g e).1) (f (g e).2) + jump (h (g e).1) (h (g e).2) = 1 := by
    rcases hd : g e with ⟨_|a,_|b⟩ <;> simp [star,hd] at he
    · cases hf : f none <;> cases hb : f (some b) <;> simp [jump,h,hf,hb]
    · cases hf : f none <;> cases ha : f (some a) <;> simp [jump,h,hf,ha]
  let m := ∑ e ∈ D, jump (f (g e).1) (f (g e).2)
  have heq : boundary (fun e : ↥D => g e.val) f = m :=
    sum_coe_sort D (fun e => jump (f (g e).1) (f (g e).2))
  rw [heq] at ho ⊢
  have hsum : boundary g f + boundary g h = m + m + 4 := by
    unfold boundary
    rw [← sum_add_distrib,← sum_sdiff (subset_univ (star g none))]
    congr 1
    · simp only [sum_add_distrib]
      exact congrArg (m + ·) (sum_congr rfl hi)
    · rw [sum_congr rfl hr,sum_const,smul_eq_mul,mul_one,hg.degree]
  have hn : PathSubtour.Nonconstant f ∧ PathSubtour.Nonconstant h := by
    obtain ⟨e,he,hp⟩ := exists_ne_zero_of_sum_ne_zero ho.pos.ne'
    have hp' := (hi e he).trans_ne hp
    exact ⟨⟨(g e).1,(g e).2,by intro h; simp [jump,h] at hp⟩,
      ⟨(g e).1,(g e).2,by intro h; simp [jump,h] at hp'⟩⟩
  have := hg.cuts f hn.1
  have hh := hg.cuts h hn.2
  obtain ⟨k,hk⟩ := ho
  omega

omit [Fintype E] [DecidableEq E] in
/-- A law on joins of prescribed terminals with cost one third of the total.
Only cuts with an odd number of terminals need the lower bound. -/
theorem third_parities {W : Type} [Fintype W] [DecidableEq W]
    {g : E → W × W} (hl : ∀ e, (g e).1 ≠ (g e).2)
    (D : Finset E) (S : Finset W)
    (hc : ∀ U : Finset W, Odd (U ∩ S).card →
      3 ≤ boundary (fun e : D => g e.val) (fun v => decide (v ∈ U))) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (J : I → Type) (_ : ∀ i, Fintype (J i))
      (d : ∀ i, J i → W × W),
      (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i j, ∃ e ∈ D, d i j = g e ∨ d i j = (g e).swap) ∧
      (∀ i, ∀ f : W → ZMod 2, (∑ j, (f (d i j).1 + f (d i j).2)) =
        ∑ v ∈ S, f v) ∧
      ∀ c : W → W → ℝ, (∀ a b, c a b = c b a) → (∀ a, c a a = 0) →
        (∑ i, p i * ∑ j, c (d i j).1 (d i j).2) = (∑ e ∈ D, c (g e).1 (g e).2) / 3 := by
  classical
  let a (e : D) := g e.val
  have hcut (U : Finset W) (hu : Odd (U ∩ S).card) :
      2 ≤ cutWeight (graphPoint 3 a) U := by
    rw [graphPoint_cut]
    have hr : (3:ℝ) ≤ boundary a (fun v => decide (v ∈ U)) := by exact_mod_cast hc U hu
    push_cast
    linarith
  obtain ⟨L,_,q,J,hJ,d,hq,ht,hl',hp,hm⟩ := terminal_join S (graphPoint 3 a)
    (graphPoint_symm 3 a) (graphPoint_diag 3 a fun e => hl e.val)
    (graphPoint_nonneg 3 a) hcut
  let K := univ.filter fun i => 0 < q i
  have hsum (f : L → ℝ) :
      (∑ i : ↥K, q i.val * f i.val) = ∑ i, q i * f i := by
    rw [sum_coe_sort K (fun i => q i * f i)]
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hz : q i = 0 := le_antisymm
      (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (hq _)
    simp [hz]
  refine ⟨↥K,inferInstance,fun i => q i.val,fun i => J i.val,fun i => hJ i.val,
    fun i => d i.val,fun i => (mem_filter.mp i.property).2,?_,?_,?_,?_⟩
  · simpa using (hsum (fun _ => 1)).trans (by simpa using ht)
  · let w (u v : W) : ℝ := if u = v ∨
        (∃ e ∈ D, (u,v) = g e ∨ (v,u) = g e) then 0 else 1
    have hw (u v) : w u v = w v u := by
      simp only [w,eq_comm (a := u) (b := v),or_comm]
    have hz := hm w hw (by simp [w])
    have ha : ∀ e : ↥D, w (a e).1 (a e).2 = 0 :=
      fun e => if_pos (Or.inr ⟨e.val,e.property,Or.inl rfl⟩)
    rw [graphPoint_cost _ _ _ hw,sum_eq_zero (fun e _ => ha e)] at hz
    have hn (i) (j : J i) : 0 ≤ w (d i j).1 (d i j).2 := by unfold w; split <;> norm_num
    intro i j
    have hp' := (mem_filter.mp i.property).2
    have heq := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hq i) (sum_nonneg fun j _ => hn i j))).mp
      (by simpa using hz) i.val (mem_univ _)
    have hz' := (sum_eq_zero_iff_of_nonneg (fun j _ => hn i.val j)).mp
      ((mul_eq_zero.mp heq).resolve_left hp'.ne') j (mem_univ _)
    unfold w at hz'
    split at hz'
    next h =>
      obtain ⟨e,he,h|h⟩ := h.resolve_left (hl' _ _)
      · exact ⟨e,he,Or.inl h⟩
      · exact ⟨e,he,Or.inr (congrArg Prod.swap h)⟩
    norm_num at hz'
  · exact fun i => hp i.val
  · intro c cs cz
    rw [hsum (fun i => ∑ j, c (d i j).1 (d i j).2),hm c cs cz,graphPoint_cost _ _ _ cs]
    simp only [a,sum_coe_sort D (fun e => c (g e).1 (g e).2)]
    push_cast
    ring

#print axioms third_parities

/-- One law corrects all the odd vertices. All edges in a sample occur in the graph.
The mean cost identity also holds for signed costs. -/
theorem third_correction (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    let D := univ \ star g none
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (J : I → Type) (_ : ∀ i, Fintype (J i))
      (d : ∀ i, J i → Option V × Option V),
      (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i j, ∃ e ∈ D, d i j = g e ∨ d i j = (g e).swap) ∧
      (∀ i, ∀ f : Option V → ZMod 2, (∑ j, (f (d i j).1 + f (d i j).2)) =
        ∑ e ∈ D, (f (g e).1 + f (g e).2)) ∧
      ∀ c : Option V → Option V → ℝ, (∀ a b, c a b = c b a) → (∀ a, c a a = 0) →
        (∑ i, p i * ∑ j, c (d i j).1 (d i j).2) = (∑ e ∈ D, c (g e).1 (g e).2) / 3 := by
  classical
  intro D
  let a (e : D) := g e.val
  obtain ⟨S,_,hs,ho⟩ := odd_endpoint_set a
  have hcut (U : Finset (Option V)) (hu : Odd (U ∩ S).card) :
      3 ≤ boundary a (fun v => decide (v ∈ U)) := by
    have hh := (ho U).mp hu
    rw [card_filter] at hh
    apply odd_cut_three hg
    simpa only [boundary,jump,a,D,ne_eq,ite_not] using hh
  obtain ⟨I,hI,p,J,hJ,d,hp,ht,hd,ho',hc⟩ := third_parities hl D S hcut
  refine ⟨I,hI,p,J,hJ,d,hp,ht,hd,fun i f => ?_,hc⟩
  exact (ho' i f).trans ((hs f).symm.trans
    (sum_coe_sort D (fun e => f (g e).1 + f (g e).2)))

#print axioms third_correction

omit [Fintype V] in
/-- Each correction touches a neighbor with one edge to the root. -/
theorem third_contact (hg : Quartic g) {v : V}
    (hv : (star g (some v) ∩ star g none).card = 1)
    {J : Type} [Fintype J] {d : J → Option V × Option V}
    (hd : ∀ j, ∃ e ∈ univ \ star g none, d j = g e ∨ d j = (g e).swap)
    (hp : ∀ f : Option V → ZMod 2, (∑ j, (f (d j).1 + f (d j).2)) =
      ∑ e ∈ univ \ star g none, (f (g e).1 + f (g e).2)) :
    ∃ e, e ∉ star g none ∧ e ∈ star g (some v) ∧ ∃ j, d j = g e ∨ d j = (g e).swap := by
  let u := some v
  let f (a : Option V) : ZMod 2 := if a = u then 1 else 0
  have hstar (e : E) :
      f (g e).1 + f (g e).2 = if e ∈ star g u then 1 else 0 := by
    by_cases hl : (g e).1 = u <;> by_cases hr : (g e).2 = u <;>
      simp [f,star,hl,hr]
    decide
  have hk : (star g u \ star g none).card = 3 := by
    have hk := card_sdiff_add_card_inter (star g u) (star g none)
    rw [hg.degree,show (star g u ∩ star g none).card = 1 from hv] at hk
    omega
  have hval := hp f
  simp_rw [hstar] at hval
  have heq : ((univ \ star g none).filter fun e => e ∈ star g u) =
      star g u \ star g none := by ext; simp [and_comm]
  rw [← sum_filter,heq,sum_const,hk] at hval
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (hval.trans_ne (by decide))
  obtain ⟨e,he,he'⟩ := hd j
  refine ⟨e,(mem_sdiff.mp he).2,?_,j,he'⟩
  apply of_not_not
  intro h
  have hz := (hstar e).trans (if_neg h)
  rcases he' with h'|h'
  · exact hj (by rw [h',hz])
  · exact hj (by rw [h',Prod.fst_swap,Prod.snd_swap,add_comm,hz])

#print axioms odd_cut_three
#print axioms third_contact

end
end RailBridge.Paired
