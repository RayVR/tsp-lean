import PairSides
import PairRates

/-!
# Labels after a vertex merge

The map `joinLabel` replaces the label of `v` with the label of `u`.
- The count of labels decreases by one when `a u ≠ a v`.
- If `f` agrees on each fiber of `a`, then `joinLabel h f` agrees on each fiber of `joinLabel h a`.
- Each edge in `color x b` keeps equal labels at its endpoints after the merge.
-/

namespace RailBridge.Paired
open Finset

variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Ω]
    {g : E → V × V} {u v : V} {r s : E}

variable {α : Type} [DecidableEq α]

/-- Identify the labels of the two vertices before the merge. -/
def joinLabel {α : Type} [DecidableEq α] {u v : V} (_h : u ≠ v)
    (a : V → α) (w : Rest v) : α :=
  if a w.val = a v then a u else a w.val

omit [Fintype V] in
private theorem star_inter_ends (h : u ≠ v) {a : E} (ha : a ∈ star g u ∩ star g v) :
    ((g a).1 = u ∧ (g a).2 = v) ∨ ((g a).1 = v ∧ (g a).2 = u) := by
  simp only [mem_inter, star, mem_filter, mem_univ, true_and] at ha
  obtain ⟨hu, hv⟩ := ha
  by_cases h1 : (g a).1 = u
  · left
    refine ⟨h1, ?_⟩
    have h1v : (g a).1 ≠ v := by rw [h1]; exact h
    simp only [h1v, decide_false, ne_eq, Bool.false_eq, decide_eq_false_iff_not, not_not] at hv
    exact hv
  · right
    have h2u : (g a).2 = u := by
      simp only [h1, decide_false, ne_eq, Bool.false_eq, decide_eq_false_iff_not, not_not] at hu
      exact hu
    refine ⟨?_, h2u⟩
    have h2v : (g a).2 ≠ v := by rw [h2u]; exact h
    simp only [h2v, decide_false, ne_eq, decide_eq_false_iff_not, not_not] at hv
    exact hv

omit [Fintype V] in
private theorem joinLabel_fold (h : u ≠ v) (f : V → α) (w : V) :
    joinLabel h f (fold h w) = if f w = f v then f u else f w := by
  by_cases hw : w = v
  · subst hw
    simp [joinLabel, fold]
  · simp [joinLabel, fold, hw]

private theorem joinLabel_image (h : u ≠ v) (a : V → α) :
    univ.image (joinLabel h a) =
      if a u = a v then univ.image a else (univ.image a).erase (a v) := by
  split_ifs with huv
  · ext c
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.val, by unfold joinLabel; split_ifs <;> simp_all⟩
    · rintro ⟨w, rfl⟩
      exact ⟨fold h w, by rw [joinLabel_fold]; split_ifs <;> simp_all⟩
  · ext c
    simp only [mem_erase, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      simp only [joinLabel]
      split_ifs with hw
      · exact ⟨huv, u, rfl⟩
      · exact ⟨hw, w.val, rfl⟩
    · rintro ⟨hc, w, rfl⟩
      exact ⟨fold h w, by rw [joinLabel_fold, if_neg hc]⟩

/-- The count of labels decreases by one when `a u ≠ a v`, and stays equal when `a u = a v`. -/
theorem joinLabel_card (h : u ≠ v) (a : V → α) :
    (((univ.image a).card - 1 : ℕ) : ℝ) =
      (((univ.image (joinLabel h a)).card - 1 : ℕ) : ℝ) +
        (if a u = a v then 0 else 1) := by
  have him := joinLabel_image h a
  by_cases huv : a u = a v
  · rw [if_pos huv] at him
    simp [him, huv]
  · rw [if_neg huv] at him
    have hpos : 0 < (univ.image (joinLabel h a)).card :=
      card_pos.mpr ⟨_, mem_image_of_mem _ (mem_univ ⟨u, h⟩)⟩
    have herase : (univ.image (joinLabel h a)).card + 1 = (univ.image a).card := by
      rw [him, card_erase_add_one (mem_image_of_mem a (mem_univ v))]
    rw [if_neg huv]
    exact_mod_cast (by omega : (univ.image a).card - 1 = (univ.image (joinLabel h a)).card - 1 + 1)

omit [Fintype V] [DecidableEq V] in
/-- If `f` is constant on each fiber of `a`, then `joinLabel h f` is constant on each fiber of `joinLabel h a`. -/
theorem joinLabel_coarse (h : u ≠ v) {a f : V → α}
    (hf : ∀ i j, a i = a j → f i = f j) (i j : Rest v)
    (he : joinLabel h a i = joinLabel h a j) :
    joinLabel h f i = joinLabel h f j := by
  let p : Rest v → V := fun w => if a w.val = a v then u else w.val
  have ha (w : Rest v) : joinLabel h a w = a (p w) := by
    simp only [joinLabel, p]
    split_ifs <;> rfl
  have hfq (w : Rest v) :
      joinLabel h f w = if f (p w) = f v then f u else f (p w) := by
    by_cases hw : a w.val = a v
    · simp [joinLabel, p, hw, hf _ _ hw]
    · simp [joinLabel, p, hw]
  rw [hfq i, hfq j, hf (p i) (p j) (by rw [← ha i, ← ha j]; exact he)]

omit [Fintype V] in
private theorem merge_loop (h : u ≠ v) {e : E} (he : e ∈ star g u ∩ star g v) :
    (merge g h e).1 = (merge g h e).2 := by
  rcases star_inter_ends h he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [merge, fold, ha, hb, h]

omit [Fintype V] in
/-- Each edge of `color x b` gets equal labels at its merged endpoints. -/
theorem joinLabel_free (h : u ≠ v) (hr : r ∈ star g u ∩ star g v) (hs : s ∈ star g u ∩ star g v)
    {x y : E → Bool} (hy : ∀ e, e ≠ r → e ≠ s → y e = x e) (b : Bool)
    (f : V → α) (hf : ∀ e ∈ color y b, f (g e).1 = f (g e).2) :
    ∀ e ∈ color x b, joinLabel h f (merge g h e).1 = joinLabel h f (merge g h e).2 := by
  intro e he
  by_cases her : e = r
  · subst her
    exact congrArg (joinLabel h f) (merge_loop h hr)
  by_cases hes : e = s
  · subst hes
    exact congrArg (joinLabel h f) (merge_loop h hs)
  have hey : e ∈ color y b := by
    simp only [color, mem_filter, mem_univ, true_and] at he ⊢
    rw [hy e her hes, he]
  simp only [merge, joinLabel_fold, hf e hey]

#print axioms joinLabel_card
#print axioms joinLabel_coarse
#print axioms joinLabel_free

end RailBridge.Paired

/-!
# Charge on two edges between two vertices

Two edges between two vertices have separation probability two thirds.
The total charge on the two vertices is a maximum of one third.
-/

namespace RailBridge.Paired
open Finset

variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Ω]
    {g : E → V × V} {u v : V} {r s : E}

omit [Fintype V] [Fintype Ω] in
private theorem eq_of_shared {α : Type} {e : E} (h : u ≠ v)
    (he : e ∈ star g u ∩ star g v) {F : V → α}
    (hF : F (g e).1 = F (g e).2) : F u = F v := by
  rcases star_inter_ends h he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp only [ha, hb] at hF <;> first | exact hF | exact hF.symm

omit [Fintype V] [Fintype Ω] in
private theorem pair_sum_le {α : Type} [DecidableEq α] (h : u ≠ v)
    (hr : r ∈ star g u ∩ star g v) (hs : s ∈ star g u ∩ star g v)
    (x : E → Bool) (F : Bool → V → α)
    (hc : ∀ b, ∀ e ∈ color x b, F b (g e).1 = F b (g e).2) :
    (∑ b : Bool, if F b u = F b v then (0:ℝ) else 1) ≤ 1 - diff (x r) (x s) := by
  have hfr : F (x r) u = F (x r) v :=
    eq_of_shared h hr (hc (x r) r (by simp [color]))
  have hfs : F (x s) u = F (x s) v :=
    eq_of_shared h hs (hc (x s) s (by simp [color]))
  cases hxr : x r <;> cases hxs : x s <;>
    simp_all [diff, Fintype.sum_bool] <;>
    split_ifs <;> norm_num

omit [Fintype V] in
/-- Two edges between `u` and `v` have separation probability two thirds.
The total charge on `u` and `v` is a maximum of one third. -/
theorem two_rank_charge (h : u ≠ v) (hr : r ∈ star g u ∩ star g v) (hs : s ∈ star g u ∩ star g v)
    {p : Ω → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (y : Ω → E → Bool)
    (hsep : sep p y r s = 2/3)
    {α : Type} [DecidableEq α] (a : V → α) (f : Ω × Bool → V → α)
    (hc : ∀ i : Ω × Bool, ∀ e ∈ color (y i.1) i.2, f i (g e).1 = f i (g e).2)
    (hf : ∀ i z w, a z = a w → f i z = f i w) :
    (∑ i, p i.1 * (if f i u = f i v then (0:ℝ) else 1)) ≤
      (if a u = a v then 0 else 1) * (1/3) := by
  by_cases ha : a u = a v
  · simp [ha, hf _ u v ha]
  · simp only [ha, ↓reduceIte, one_mul]
    rw [Fintype.sum_prod_type]
    have hle : ∀ w : Ω,
        (∑ b : Bool, p w * (if f (w, b) u = f (w, b) v then (0:ℝ) else 1)) ≤
          p w * (1 - diff (y w r) (y w s)) := fun w => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (pair_sum_le h hr hs (y w) (fun b => f (w, b)) (fun b e he => hc (w, b) e he))
        (h0 w)
    calc
      ∑ w : Ω, ∑ b : Bool, p w * (if f (w, b) u = f (w, b) v then (0:ℝ) else 1)
        ≤ ∑ w : Ω, p w * (1 - diff (y w r) (y w s)) := sum_le_sum fun w _ => hle w
      _ = (∑ w : Ω, p w) - sep p y r s := by
          simp only [sep, rate, mul_sub, mul_one, sum_sub_distrib]
      _ = 1/3 := by linarith

#print axioms two_rank_charge

end RailBridge.Paired

namespace RailBridge.Paired
open Finset

variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype Ω]
    {g : E → V × V} {u v : V} {r s : E}

omit [DecidableEq V] in
/-- Two copies of each outcome keep the rank bound. -/
theorem ColorRank.coin {p : Ω → ℝ} {x : Ω → E → Bool} (ho : ColorRank g p x)
    {q : Ω × Bool → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q (i,false) + q (i,true) = p i) :
    ColorRank g q (fun i => x i.1) := by
  intro α _ h f hc hf
  let pick : Ω × Bool → Bool := fun ic =>
    decide ((univ.image (f ((ic.1, false), ic.2))).card ≤
      (univ.image (f ((ic.1, true), ic.2))).card)
  let f' : Ω × Bool → V → α := fun ic => f ((ic.1, pick ic), ic.2)
  have hle (i : Ω) (b c : Bool) :
      (((univ.image (f ((i, b), c))).card - 1 : ℕ) : ℝ) ≤
        (((univ.image (f' (i, c))).card - 1 : ℕ) : ℝ) := by
    apply Nat.cast_le.mpr
    apply Nat.sub_le_sub_right
    dsimp only [f', pick]
    cases b <;> by_cases hle' : (univ.image (f ((i, false), c))).card ≤
        (univ.image (f ((i, true), c))).card <;> simp [hle']
    omega
  have hsum :
      (∑ j : (Ω × Bool) × Bool, q j.1 * (((univ.image (f j)).card - 1 : ℕ) : ℝ)) ≤
        ∑ ic : Ω × Bool, p ic.1 * (((univ.image (f' ic)).card - 1 : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun c _ => ?_
    calc
      ∑ b : Bool, q (i, b) * (((univ.image (f ((i, b), c))).card - 1 : ℕ) : ℝ)
        ≤ ∑ b : Bool, q (i, b) * (((univ.image (f' (i, c))).card - 1 : ℕ) : ℝ) :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hle i b c) (h0 (i, b))
      _ = (∑ b : Bool, q (i, b)) * (((univ.image (f' (i, c))).card - 1 : ℕ) : ℝ) := by
          rw [sum_mul]
      _ = p i * (((univ.image (f' (i, c))).card - 1 : ℕ) : ℝ) := by
          rw [Fintype.sum_bool, add_comm, h1 i]
  exact hsum.trans (ho h f' (fun ic e he => hc ((ic.1, pick ic), ic.2) e he)
    (fun ic a b hab => hf ((ic.1, pick ic), ic.2) a b hab))

#print axioms ColorRank.coin

end RailBridge.Paired

/-!
# A split with two parallel edges preserves the rank bound

If the two vertices have different parts, the partition rank increases by one.
Only a color that misses both edges can require one more connection.
-/

namespace RailBridge.Paired
open Finset

variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Ω]
    {g : E → V × V} {u v : V} {r s : E}

/-- The rate on the two parallel edges pays for the increase in rank in each partition. -/
theorem rank_merge (h : u ≠ v) (hr : r ∈ star g u ∩ star g v) (hs : s ∈ star g u ∩ star g v)
    {p : Ω → ℝ} {x : Ω → E → Bool} (ho : ColorRank (merge g h) p x)
    {q : Ω × Bool → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q (i,false) + q (i,true) = p i)
    (h2 : ∑ i, q i = 1) (y : Ω × Bool → E → Bool)
    (hy : ∀ i e, e ≠ r → e ≠ s → y i e = x i.1 e)
    (hsep : sep q y r s = 2/3) :
    ColorRank g q y := by
  intro α _ a f hc hf
  have hold := ho.coin h0 h1 (joinLabel h a) (fun i => joinLabel h (f i))
    (fun i => joinLabel_free h hr hs (hy i.1) i.2 _ (hc i))
    (fun i => joinLabel_coarse h (hf i))
  have hadd := two_rank_charge h hr hs h0 h2 y hsep a f hc hf
  simp only [joinLabel_card h, mul_add, sum_add_distrib, add_mul]
  exact add_le_add hold hadd

#print axioms rank_merge

end RailBridge.Paired

/-!
# Split a vertex and insert two parallel edges

The merged vertex has one marked pair.
Its separation probability pays for the change in rank.
The distribution keeps all other edge colors.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r s : E}


/-- Split the merged vertex for each choice of marks at the new vertices. -/
theorem marked_lift (hq : Quartic g) (h : u ≠ v) (hrs : r ≠ s)
    (hp : star g u ∩ star g v = {r,s}) (hm : Marked (merge g h)) : Marked g := by
  intro A B hAB
  have hr : r ∈ star g u ∩ star g v := by simp [hp]
  have hs : s ∈ star g u ∩ star g v := by simp [hp]
  obtain ⟨a,b,ha⟩ := choose_side (hq.degree u) hrs (mem_inter.mp hr).1 (mem_inter.mp hs).1
    (hAB u).1 (hAB u).2.1 (hAB u).2.2
  obtain ⟨c,d,hc⟩ := choose_side (hq.degree v) hrs (mem_inter.mp hr).2 (mem_inter.mp hs).2
    (hAB v).1 (hAB v).2.1 (hAB v).2.2
  obtain ⟨hs0,hac,had,hbc,hbd⟩ := side_join h hrs hp ha hc
  let mark (C : V → E) (e : E) (w : Rest v) := if w.val = u then e else C w.val
  have hm0 : ∀ w, mark A a w ∈ star (merge g h) w ∧ mark B b w ∈ star (merge g h) w ∧
      mark A a w ≠ mark B b w := by
    intro w
    by_cases hw : w.val = u
    · have hw' : w = ⟨u,h⟩ := Subtype.ext hw
      rw [hw', hs0]
      simp [mark, ha.ab]
    · simpa [mark, hw, merge_other g h w hw] using hAB w.val
  obtain ⟨Ω, _, p, x, hp0, hp1, hpar, ho, heq, hup⟩ := hm (mark A a) (mark B b) hm0
  have hab : sep p x a b = 2/3 := by simpa [mark] using heq ⟨u,h⟩
  have hacRate : sep p x a c ≤ 2/3 := hup ⟨u,h⟩ a (by simp [hs0]) c (by simp [hs0])
  have he : ∀ i, (x i a ^^ x i b) = (x i c ^^ x i d) := by
    intro i
    have hi := hpar i ⟨u,h⟩
    simpa [hs0, ha.ab, hc.ab, hac, had, hbc, hbd, even_bits] using hi
  obtain ⟨q,y,hq0,hq1,hqm,hold,hu,hv,hrsrate,har,hcr,hbr,hdr⟩ :=
    relay hrs ha.ar ha.as' ha.br ha.bs hc.ar hc.as' hc.br hc.bs p hp0 hp1 x hab hacRate he
  obtain ⟨hAu,hU⟩ := side_rates ha q y hu ((sep_xor hu).trans hrsrate) har hbr
  obtain ⟨hAv,hV⟩ := side_rates hc q y hv ((sep_xor hv).trans hrsrate) hcr hdr
  have hother (w : V) (hwu : w ≠ u) (hwv : w ≠ v) (e : E) (he' : e ∈ star g w) :
      ∀ i, y i e = x i.1 e := by
    intro i
    refine hold i e ?_ ?_
    · rintro rfl
      exact outside_pair g h ⟨w,hwv⟩ hwu hr he'
    · rintro rfl
      exact outside_pair g h ⟨w,hwv⟩ hwu hs he'
  refine ⟨Ω × Bool, inferInstance, q, y, hq0, hq1, ?_,
    rank_merge h hr hs ho hq0 hqm hq1 y hold hrsrate, ?_, ?_⟩
  · intro i w
    by_cases hwu : w = u
    · subst w
      simpa [ha.edges, ha.ab, ha.ar, ha.as', ha.br, ha.bs, hrs, even_bits] using hu i
    by_cases hwv : w = v
    · subst w
      simpa [hc.edges, hc.ab, hc.ar, hc.as', hc.br, hc.bs, hrs, even_bits] using hv i
    have hi := hpar i.1 ⟨w,hwv⟩
    rw [merge_other g h ⟨w,hwv⟩ hwu] at hi
    convert hi using 1
    exact sum_congr rfl fun e he' => congrArg Bool.toNat (hother w hwu hwv e he' i)
  · intro w
    by_cases hwu : w = u
    · exact hwu.symm ▸ hAu
    by_cases hwv : w = v
    · exact hwv.symm ▸ hAv
    rw [sep_relay hqm (hother w hwu hwv _ (hAB w).1) (hother w hwu hwv _ (hAB w).2.1)]
    simpa [mark, hwu] using heq ⟨w,hwv⟩
  · intro w
    by_cases hwu : w = u
    · exact hwu.symm ▸ hU
    by_cases hwv : w = v
    · exact hwv.symm ▸ hV
    intro e he' f hf
    rw [sep_relay hqm (hother w hwu hwv _ he') (hother w hwu hwv _ hf)]
    exact hup ⟨w,hwv⟩ e (by rw [merge_other _ _ _ hwu]; exact he') f
      (by rw [merge_other _ _ _ hwu]; exact hf)

#print axioms marked_lift

end RailBridge.Paired
