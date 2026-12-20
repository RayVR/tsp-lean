import PairSides
import PairRates

/-!
# Ordered pair bound after a merge

Put the merged pair first at rank zero.
Lift each initial pair and add one to its rank.
The separation rate limits the loss on the first pair.
A witness cut for a lifted pair puts the two merged vertices on the same side.
Thus each lifted pair keeps its initial loss bound.
-/

namespace RailBridge.Paired
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r s : E}

private def lift (e : Rest v × Rest v) : V × V :=
  (e.1.1, e.2.1)

private def rank (h : u ≠ v) (k : Rest v × Rest v → ℕ) (e : V × V) : ℕ :=
  if e = (u, v) then 0 else k (fold h e.1, fold h e.2) + 1

private theorem rank_lift (h : u ≠ v) (k : Rest v × Rest v → ℕ) (e : Rest v × Rest v) :
    rank h k (lift e) = k e + 1 := by
  simp [rank, lift, fold, e.1.2, e.2.2]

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

private theorem connected_lift (h : u ≠ v) {F : Finset (Rest v × Rest v)} (hc : Connected id F) :
    Connected id (insert (u, v) (F.image lift)) := by
  intro z hz a b
  have huv : z u = z v := hz (u, v) (mem_insert_self _ _)
  have hfold (w : V) : z (fold h w).1 = z w := by
    by_cases hw : w = v
    · subst hw; simp [fold, huv]
    · simp [fold, hw]
  have hc' := hc (fun w => z w.1) fun e he =>
    hz (lift e) (mem_insert_of_mem (mem_image_of_mem lift he))
  rw [← hfold a, ← hfold b]
  exact hc' (fold h a) (fold h b)

private theorem loss_first_le (h : u ≠ v)
    (hr : r ∈ star g u ∩ star g v) (hs : s ∈ star g u ∩ star g v)
    (F' : Finset (V × V)) (k' : V × V → ℕ) (z : E → Bool) :
    loss g z F' k' (u, v) ≤ 1 - diff (z r) (z s) := by
  have hno : ∀ a ∈ star g u ∩ star g v, ∀ b : Bool, z a = b →
      ¬ FirstMiss g (color z b) F' k' (u, v) := by
    rintro a ha b hab ⟨f, hfS, hne, _⟩
    have hfa : f (g a).1 = f (g a).2 := hfS a (mem_filter.mpr ⟨mem_univ _, hab⟩)
    rcases star_inter_ends h ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (by simpa [h1, h2] using hfa)
    · exact hne (by simpa [h1, h2] using hfa.symm)
  classical
  unfold loss diff
  rw [Fintype.sum_bool]
  cases htr : z r <;> cases hts : z s
  · have hf := hno r hr false htr
    simp only [hf, ↓reduceIte, add_zero, sub_zero]
    split_ifs <;> norm_num
  · have hf := hno r hr false htr
    have ht := hno s hs true hts
    simp [hf, ht]
  · have ht := hno r hr true htr
    have hf := hno s hs false hts
    simp [hf, ht]
  · have ht := hno r hr true htr
    simp only [ht, ↓reduceIte, zero_add, sub_zero]
    split_ifs <;> norm_num

private theorem firstMiss_lift (h : u ≠ v)
    (hr : r ∈ star g u ∩ star g v) (hs : s ∈ star g u ∩ star g v)
    {F : Finset (Rest v × Rest v)} {k : Rest v × Rest v → ℕ}
    {x' y' : E → Bool} (hy : ∀ a, a ≠ r → a ≠ s → y' a = x' a)
    {b : Bool} {e : Rest v × Rest v}
    (hm : FirstMiss g (color y' b) (insert (u, v) (F.image lift)) (rank h k) (lift e)) :
    FirstMiss (merge g h) (color x' b) F k e := by
  obtain ⟨z, hzS, hsep_e, hmin⟩ := hm
  have huv : z u = z v := by
    by_contra hne
    have hle := hmin (u, v) (mem_insert_self _ _) hne
    rw [rank_lift, rank, if_pos rfl] at hle
    omega
  have hfold (w : V) : z (fold h w).1 = z w := by
    by_cases hw : w = v
    · subst hw; simp [fold, huv]
    · simp [fold, hw]
  refine ⟨fun w => z w.1, ?_, hsep_e, ?_⟩
  · intro a ha
    change z (fold h (g a).1).1 = z (fold h (g a).2).1
    rw [hfold (g a).1, hfold (g a).2]
    by_cases har : a = r
    · subst har
      rcases star_inter_ends h hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, huv]
    · by_cases has : a = s
      · subst has
        rcases star_inter_ends h hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, huv]
      · apply hzS a
        simp only [color, mem_filter, mem_univ, true_and] at ha ⊢
        rw [hy a har has, ha]
  · intro d hd hzd
    have hle := hmin (lift d) (mem_insert_of_mem (mem_image_of_mem lift hd)) hzd
    rw [rank_lift, rank_lift] at hle
    omega

private theorem loss_lift_le (h : u ≠ v)
    (hr : r ∈ star g u ∩ star g v) (hs : s ∈ star g u ∩ star g v)
    {F : Finset (Rest v × Rest v)} {k : Rest v × Rest v → ℕ}
    {x' y' : E → Bool} (hy : ∀ a, a ≠ r → a ≠ s → y' a = x' a)
    (e : Rest v × Rest v) :
    loss g y' (insert (u, v) (F.image lift)) (rank h k) (lift e) ≤
      loss (merge g h) x' F k e := by
  classical
  unfold loss
  apply sum_le_sum
  intro b _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (firstMiss_lift h hr hs hy h1) h2
  · norm_num
  · exact le_rfl

/-- A merge of two vertices keeps `Ordered` when two parallel edges have separation rate two thirds. -/
theorem ordered_merge {Ω : Type} [Fintype Ω]
    (h : u ≠ v) (hr : r ∈ star g u ∩ star g v) (hs : s ∈ star g u ∩ star g v)
    {p : Ω → ℝ} {x : Ω → E → Bool} (ho : Ordered (merge g h) p x)
    {q : Ω × Bool → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q (i,false) + q (i,true) = p i)
    (h2 : ∑ i, q i = 1) (y : Ω × Bool → E → Bool)
    (hy : ∀ i e, e ≠ r → e ≠ s → y i e = x i.1 e)
    (hsep : sep q y r s = 2/3) :
    Ordered g q y := by
  obtain ⟨F, k, hc, hb⟩ := ho
  refine ⟨insert (u, v) (F.image lift), rank h k, connected_lift h hc, ?_⟩
  intro e' he'
  rcases mem_insert.mp he' with rfl | he'
  · calc ∑ i, q i * loss g (y i) (insert (u, v) (F.image lift)) (rank h k) (u, v)
      _ ≤ ∑ i, q i * (1 - diff (y i r) (y i s)) :=
          sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (loss_first_le h hr hs _ _ (y i)) (h0 i)
      _ = ∑ i, q i - sep q y r s := by
          simp only [sep, rate, mul_sub, mul_one, sum_sub_distrib]
      _ ≤ 1/3 := by linarith
  · obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    calc ∑ i, q i * loss g (y i) (insert (u, v) (F.image lift)) (rank h k) (lift e)
      _ ≤ ∑ i, q i * loss (merge g h) (x i.1) F k e :=
          sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (loss_lift_le h hr hs (hy i) e) (h0 i)
      _ = ∑ a, (q (a, false) + q (a, true)) * loss (merge g h) (x a) F k e := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_bool, add_comm, ← add_mul]
      _ = ∑ a, p a * loss (merge g h) (x a) F k e := by
          simp only [h1]
      _ ≤ 1/3 := hb e he

#print axioms ordered_merge

end RailBridge.Paired

/-!
# Split a vertex and insert two parallel edges

The merged vertex has one marked pair.
Its separation probability pays for the first pair test after the split.
The distribution keeps all other edge colors.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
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
    ordered_merge h hr hs ho hq0 hqm hq1 y hold hrsrate, ?_, ?_⟩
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
