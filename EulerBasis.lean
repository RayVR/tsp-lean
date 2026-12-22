import IncidenceFlow

/-!
# Transition equations on a quartic graph

The marked pair contains the first two edges of each star.
The allowed transitions pair each marked edge with an unmarked edge.
The turn value of a flow is zero if the flow agrees on the two pairs of the transition.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}

def marks (p : V → Fin 4 → E) (v : V) (x : E → ZMod 2) : ZMod 2 :=
  x (p v 0) + x (p v 1)

def turn (p : V → Fin 4 → E) (d : V → ZMod 2) (v : V) (x : E → ZMod 2) : ZMod 2 :=
  x (p v 0) + x (p v 2) + d v * marks p v x

/-- One flow changes its value at the two visits to each specified vertex. -/
def TurnBasis (g : E → V × V) (p : V → Fin 4 → E) (d : V → ZMod 2)
    (U : V → E → ZMod 2) : Prop :=
  ∀ j, Flow g (U j) ∧ ∀ i, turn p d i (U j) = if i = j then 1 else 0

/-- The other allowed transition gives the matrix, with its diagonal. -/
def other (p : V → Fin 4 → E) (d : V → ZMod 2) (U : V → E → ZMod 2) (i j : V) :
    ZMod 2 := turn p d i (U j) + marks p i (U j)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem turn_add (p : V → Fin 4 → E) (d : V → ZMod 2) (v : V) (x y : E → ZMod 2) :
    turn p d v (fun e => x e + y e) = turn p d v x + turn p d v y := by
  unfold turn marks
  ring

omit [DecidableEq E] in
theorem flow_stars : Flow g x ↔ ∀ v, ∑ e ∈ star g v, x e = 0 := by
  constructor
  · intro h v
    rw [← star_value]
    apply h
  intro h f
  rw [← star_boundary]
  simp only [h,zero_mul,sum_const_zero]

omit [Fintype V] in
theorem star_four (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (v : V) (x : E → ZMod 2) :
    ∑ e ∈ star g v, x e = x (p v 0) + x (p v 1) + x (p v 2) + x (p v 3) := by
  rw [← (hp v).2,sum_image (hp v).1.injOn, Fin.sum_univ_four]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma pairing (a b c f h j k l t : ZMod 2) (h₁ : a+b+c+f = 0)
    (h₂ : h+j+k+l = 0) :
    (a+c+t*(a+b))*(h+j) + (a+b)*(h+k+t*(h+j)) = a*h+b*j+c*k+f*l := by
  have h : ∀ a b c h j k t : ZMod 2,
      (a+c+t*(a+b))*(h+j) + (a+b)*(h+k+t*(h+j)) =
        a*h+b*j+c*k+(a+b+c)*(h+j+k) := by decide
  rw [h,show f = a+b+c from by simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right h₁,
    show l = _ from by simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right h₂]

/-- The two local tests give the parity of the common edges at one vertex. -/
theorem star_pairing (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (d : V → ZMod 2) (hx : Flow g x) (hy : Flow g y) (v : V) :
    turn p d v x * marks p v y + marks p v x * turn p d v y =
      ∑ e ∈ star g v, x e * y e := by
  have h := flow_stars.mp hx v
  have k := flow_stars.mp hy v
  rw [star_four hp] at h k
  rw [star_four hp v (fun e => x e * y e)]
  exact pairing _ _ _ _ _ _ _ _ _ h k

omit [DecidableEq E] in
theorem total_stars (g : E → V × V) (x : E → ZMod 2) :
    ∑ v, ∑ e ∈ star g v, x e = 0 := by
  simpa [Binary.diff] using star_boundary (g := g) x (fun _ => 1)

theorem turn_symmetry (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (d : V → ZMod 2) (hx : Flow g x) (hy : Flow g y) :
    ∑ v, turn p d v x * marks p v y = ∑ v, marks p v x * turn p d v y := by
  rw [← sub_eq_zero,CharTwo.sub_eq_add,← sum_add_distrib]
  simp_rw [star_pairing hp d hx hy]
  exact total_stars _ _

theorem TurnBasis.symm (h : TurnBasis g p d U)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v) (v w : V) :
    other p d U v w = other p d U w v := by
  have he := turn_symmetry hp d (h v).1 (h w).1
  simp [(h v).2,(h w).2,ite_mul,mul_ite] at he
  simp only [other,(h v).2,(h w).2, he, eq_comm (a := v) (b := w)]

#print axioms TurnBasis.symm
end
end RailBridge.Turns

/-!
# Existence of an Euler basis with specified marks

Choose allowed transitions with a minimum number of flows that agree at each turn.
A change at one vertex can remove a nonconstant flow from this kernel without a new member.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}

theorem star_flat (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (hx : Flow g x) (v : V) (ht : turn p d v x = 0) (hm : marks p v x = 0) :
    ∀ e ∈ star g v, x e = x (p v 0) := by
  have h := flow_stars.mp hx v
  rw [star_four hp] at h
  have h₁ := sub_eq_zero.mp (show x (p v 0) - x (p v 1) = 0 by rw [CharTwo.sub_eq_add]; exact hm)
  rw [turn,hm,mul_zero,add_zero,← CharTwo.sub_eq_add] at ht
  have h₂ := sub_eq_zero.mp ht
  rw [← h₁,CharTwo.add_self_eq_zero,zero_add,← h₂,← CharTwo.sub_eq_add] at h
  have h₃ := sub_eq_zero.mp h
  rw [← (hp v).2]
  intro e he
  obtain ⟨i, _, rfl⟩ := mem_image.mp he
  fin_cases i
  · rfl
  · exact h₁.symm
  · exact h₂.symm
  · exact h₃.symm

omit [Fintype V] [DecidableEq E] in
theorem end_stars (hl : ∀ e, (g e).1 ≠ (g e).2) (e : E) :
    e ∈ star g (g e).1 ∧ e ∈ star g (g e).2 := by
  simp [Paired.star,hl e,(hl e).symm]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem label_const {W : Finset E} (hc : Connected g W) (f : V → ZMod 2)
    (hf : ∀ e ∈ W, f (g e).1 = f (g e).2) (a b : V) : f a = f b := by
  have h := hc (fun v => decide (f v = f a)) (fun e he => by dsimp; rw [hf e he]) a b
  symm
  simpa using h

omit [Fintype V] [DecidableEq E] in
theorem flat_constant (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {f : V → ZMod 2} (hf : ∀ v, ∀ e ∈ star g v, x e = f v) (a b : E) :
    x a = x b := by
  rw [hf _ a (end_stars hl a).1,hf _ b (end_stars hl b).1]
  apply label_const (connected_of_four_cuts hg.cuts)
  intro e _
  exact (hf _ _ (end_stars hl e).1).symm.trans (hf _ _ (end_stars hl e).2)

/-- At a minimum only the two constant flows can have zero turn values. -/
private theorem minimize_turns (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v) :
    ∃ d, ∀ x, Flow g x → (∀ v, turn p d v x = 0) → ∀ a b, x a = x b := by
  classical
  let K (d : V → ZMod 2) := univ.filter fun x => Flow g x ∧ ∀ v, turn p d v x = 0
  obtain ⟨d, _, hd⟩ := exists_min_image univ (fun d => (K d).card) univ_nonempty
  refine ⟨d, fun x hx hz => flat_constant hg hl (f := fun v => x (p v 0)) ?_⟩
  intro v
  apply star_flat hp hx v (hz v)
  by_contra hn
  let k (u : V) := if u = v then d u + 1 else d u
  have flip (y : E → ZMod 2) : turn p k v y = turn p d v y + marks p v y := by
    simp only [turn,k,if_true]
    ring
  have hlt : K k ⊂ K d := by
    constructor
    · intro y hy
      obtain ⟨_,hf,hy⟩ := mem_filter.mp hy
      have he (u : V) (hu : u ≠ v) : turn p d u y = 0 := by
        simpa [turn,k,hu] using hy u
      have hh := turn_symmetry hp d hx hf
      simp only [hz,zero_mul,sum_const_zero] at hh
      rw [sum_eq_single v (fun u _ hu => by rw [he u hu,mul_zero])
        (by simp)] at hh
      have hv := (mul_eq_zero.mp hh.symm).resolve_left hn
      exact mem_filter.mpr ⟨mem_univ _,hf,fun u => if h : u = v then h.symm ▸ hv else he u h⟩
    · intro h
      have a := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ x,hx,hz⟩))).2.2 v
      rw [flip,hz,zero_add] at a
      exact hn a
  exact not_lt_of_ge (hd k (mem_univ _)) (card_lt_card hlt)

omit [DecidableEq E] in
private theorem four_count (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    Fintype.card E = 2 * Fintype.card V := by
  have hc (e : E) : (univ.filter fun v => decide ((g e).1 = v) ≠ decide ((g e).2 = v)) =
      ({(g e).1,(g e).2} : Finset V) := by
    ext v
    have := hl e
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    by_cases ha : (g e).1 = v <;> by_cases hb : (g e).2 = v <;> simp_all [eq_comm]
  have he : (∑ v, (star g v).card) = ∑ _ : E, 2 := by
    simp only [Paired.star,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← card_filter,hc,card_pair (hl e)]
  simp only [hg.degree,sum_const,card_univ,smul_eq_mul] at he
  omega

omit [DecidableEq E] in
theorem fill_star (g : E → V × V) (x : E → ZMod 2) (s : V)
    (h : ∀ v, v ≠ s → ∑ e ∈ star g v, x e = 0) : Flow g x := by
  rw [flow_stars]
  intro v
  obtain rfl|h' := eq_or_ne v s
  · have hs := total_stars g x
    rw [sum_eq_single v (fun w _ hw => h w hw) (by simp)] at hs
    exact hs
  exact h v h'

/-- A transition basis exists for each order of the incident edges. -/
theorem exists_turn_basis (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v) (s : V) :
    ∃ d U, TurnBasis g p d U := by
  obtain ⟨d,hd⟩ := minimize_turns hg hl hp
  let L (x : E → ZMod 2) (v : V) :=
    (turn p d v x, if v = s then x (p s 0) else ∑ e ∈ star g v, x e)
  have hb : Function.Bijective L := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [four_count hg hl,pow_mul, sq]⟩
    intro x y he
    have hf : Flow g (fun e => x e + y e) := by
      apply fill_star g _ s
      intro v hv
      have hh := congrArg Prod.snd (congrFun he v)
      simp only [L,if_neg hv] at hh
      rw [sum_add_distrib, hh,CharTwo.add_self_eq_zero]
    have ht (v : V) : turn p d v (fun e => x e + y e) = 0 := by
      rw [turn_add,show turn p d v x = turn p d v y from congrArg Prod.fst (congrFun he v),
        CharTwo.add_self_eq_zero]
    have hh : x (p s 0) = y (p s 0) := by simpa [L] using congrArg Prod.snd (congrFun he s)
    funext e
    rw [← sub_eq_zero,CharTwo.sub_eq_add,hd _ hf ht e (p s 0),hh,CharTwo.add_self_eq_zero]
  choose U hU using fun j : V => hb.2 (fun i => (if i = j then 1 else 0, 0))
  refine ⟨d,U,fun j => ⟨fill_star g _ s ?_,fun i => congrArg Prod.fst (congrFun (hU j) i)⟩⟩
  intro v hv
  simpa [L,hv] using congrArg Prod.snd (congrFun (hU j) v)

#print axioms exists_turn_basis
end
end RailBridge.Turns

/-!
# Connectivity of the interlacement graph

Let a vertex partition have no contacts across it.
Split each binary flow into two flows according to the partition.
On the opposite side each summand is constant at each star.
A flow that connects all vertices and omits one specified edge gives a contradiction.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}

omit [DecidableEq E] in
theorem TurnBasis.prescribe (h : TurnBasis g p d U) (c : V → ZMod 2) :
    ∃ x, Flow g x ∧ ∀ v, turn p d v x = c v := by
  refine ⟨fun e => ∑ j, c j * U j e,?_,?_⟩
  · intro f
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← mul_sum,(h j).1 f,mul_zero]
  intro v
  have he : turn p d v (fun e => ∑ j, c j * U j e) = ∑ j, c j * turn p d v (U j) := by
    unfold turn marks
    rw [← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [he]
  simp [fun j => (h j).2 v,mul_ite]

theorem TurnBasis.read_marks (h : TurnBasis g p d U)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (hx : Flow g x) (i : V) :
    marks p i x = ∑ j, marks p j (U i) * turn p d j x := by
  have hh := turn_symmetry hp d (h i).1 hx
  simpa only [(h i).2,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true] using hh

/-- Interlaced vertices have a nonzero off-diagonal entry. -/
def contact (p : V → Fin 4 → E) (d : V → ZMod 2) (U : V → E → ZMod 2)
    (i j : V) : Prop := i ≠ j ∧ other p d U i j = 1

theorem TurnBasis.contact_symm (h : TurnBasis g p d U)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    {i j : V} (ha : contact p d U i j) : contact p d U j i :=
  ⟨ha.1.symm, (h.symm hp j i).trans ha.2⟩

theorem TurnBasis.contact_connected (h : TurnBasis g p d U) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (z : V → Bool) (hz : ∀ v w, contact p d U v w → z v = z w) :
    ∀ v w, z v = z w := by
  apply connected_of_four_cuts hg.cuts
  intro a _
  by_contra hn
  have he : ∃ e, e ≠ a := by
    by_contra! he
    exact (hp (g a).1).1.ne (by decide : (0 : Fin 4) ≠ 1)
      ((he _).trans (he _).symm)
  obtain ⟨e,he⟩ := he
  obtain ⟨x,hx,_,ha,hc⟩ := incidence_flow hg.cuts he
  obtain ⟨y,hy,ht⟩ := h.prescribe (fun v => if z v then turn p d v x else 0)
  have hm (i : V) : marks p i y = if z i then marks p i x else 0 := by
    rw [h.read_marks hp hy,h.read_marks hp hx,ite_sum_zero]
    apply sum_congr rfl
    intro j _
    rw [ht]
    by_cases hh : z i = z j
    · rw [hh,mul_ite,mul_zero]
    have hij : j ≠ i := by rintro rfl; contradiction
    have h0 : marks p j (U i) = 0 := by
      by_contra h1
      apply hh
      symm
      apply hz j i
      refine ⟨hij,?_⟩
      rw [other,(h i).2,if_neg hij,zero_add]
      exact (show ∀ k : ZMod 2, k ≠ 0 → k = 1 by decide) _ h1
    simp [h0]
  let f (v : V) := y (p v 0) + if z v then x (p v 0) else 0
  have hv (v : V) (r : E) (hr : r ∈ star g v) :
      y r + (if z v then x r else 0) = f v := by
    cases h' : z v
    · simpa [f,h'] using star_flat hp hy v (d := d) (by simp [ht,h']) (by simp [hm,h']) r hr
    have hk : marks p v (fun r => y r + x r) = marks p v y + marks p v x := by
      unfold marks
      ring
    simpa [f,h'] using star_flat hp (hy.add hx) v (d := d)
      (by rw [turn_add]; simp [ht,h',CharTwo.add_self_eq_zero])
      (by simp [hk,hm,h',CharTwo.add_self_eq_zero]) r hr
  let k (v : V) := f v + if z v then 1 else 0
  have hk : ∀ r ∈ univ.filter (fun r => x r = 1), k (g r).1 = k (g r).2 := by
    intro r hr
    unfold k
    rw [← hv _ _ (end_stars hl r).1,← hv _ _ (end_stars hl r).2,
      (mem_filter.mp hr).2,add_assoc,add_assoc,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero]
  have ha' := label_const hc k hk (g a).1 (g a).2
  unfold k at ha'
  rw [← hv _ _ (end_stars hl a).1,← hv _ _ (end_stars hl a).2,ha] at ha'
  cases h₁ : z (g a).1 <;> cases h₂ : z (g a).2 <;> simp [h₁,h₂] at ha' hn

#print axioms TurnBasis.contact_connected
end
end RailBridge.Turns
