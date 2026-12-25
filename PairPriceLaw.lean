import StarPrices

/-!
# Prices at a pair of parallel edges

The four root states give two types of response.
For a constant pair of colors, add the cheaper edge to the repair set.
For two different colors, use the cheaper of the two assignments.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

private def pairPrices (a b : Fin 4 → ℝ) (W : ℝ) : Fin 4 → ℝ :=
  ![a 1 + b 1 + 2*W, a 0 + b 1 + 2*W, min (a 2 + b 2) (a 3 + b 3) - W,
    min (a 2 + b 3) (a 3 + b 2) - W]

private theorem pairPrices_bound {a b : Fin 4 → ℝ} (ha : PriceBound a)
    (hb : b 1 + b 2 + b 3 ≤ 0) (W : ℝ) : PriceBound (pairPrices a b W) := by
  have h2 : pairPrices a b W 0 + 2 * pairPrices a b W 2 ≤ 0 := by
    simp [pairPrices]
    linarith only [ha.1,hb,min_le_left (a 2 + b 2) (a 3 + b 3),
      min_le_right (a 2 + b 2) (a 3 + b 3)]
  have h3 : pairPrices a b W 0 + 2 * pairPrices a b W 3 ≤ 0 := by
    simp [pairPrices]
    linarith only [ha.1,hb,min_le_left (a 2 + b 3) (a 3 + b 2),
      min_le_right (a 2 + b 3) (a 3 + b 2)]
  constructor
  · simp [pairPrices]
    rcases ha.2 2 3 (by decide) (by decide) (by decide) with h|h
    · linarith only [h,hb,min_le_left (a 2 + b 2) (a 3 + b 3),
        min_le_left (a 2 + b 3) (a 3 + b 2)]
    · linarith only [h,hb,min_le_right (a 2 + b 2) (a 3 + b 3),
        min_le_right (a 2 + b 3) (a 3 + b 2)]
  · intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> first
      | exact Or.inl h2 | exact Or.inl h3 | exact Or.inr h2 | exact Or.inr h3
      | exact (hi rfl).elim | exact (hj rfl).elim | exact (hij rfl).elim


private theorem pair_bits (a b : Fin 4 → ℝ) (W : ℝ) (y : Fin 4 → Bool)
    (he : Even (∑ i, (y i).toNat)) :
    ∃ i j : Bool, Even ((y 0).toNat + (y 1).toNat + i.toNat + j.toNat) ∧
      Even ((y 2).toNat + (y 3).toNat + i.toNat + j.toNat) ∧
      (if i = j then 3*W else 0) + a (cutState ![y 0,y 1,i,j]) +
        b (cutState ![y 2,y 3,i,j]) ≤ W + pairPrices a b W (cutState y) := by
  generalize ht : cutState y = t
  obtain ⟨c,hc⟩ := state_flip (pattern t) y (pattern_even t) he ((pattern_state t).trans ht.symm)
  rw [← hc 0,← hc 1,← hc 2,← hc 3]
  fin_cases t
  · refine ⟨!c,!c,by cases c <;> decide,by cases c <;> decide,?_⟩
    cases c <;> change 3 * W + a 1 + b 1 ≤ W + (a 1 + b 1 + 2*W) <;> linarith
  · refine ⟨!c,!c,by cases c <;> decide,by cases c <;> decide,?_⟩
    cases c <;> change 3 * W + a 0 + b 1 ≤ W + (a 0 + b 1 + 2*W) <;> linarith
  · by_cases h : a 2 + b 2 ≤ a 3 + b 3
    · refine ⟨!c,c,by cases c <;> decide,by cases c <;> decide,?_⟩
      cases c <;> change 0 + a 2 + b 2 ≤ W + (min (a 2 + b 2) (a 3 + b 3) - W) <;>
        rw [min_eq_left h] <;> linarith
    · refine ⟨c,!c,by cases c <;> decide,by cases c <;> decide,?_⟩
      cases c <;> change 0 + a 3 + b 3 ≤ W + (min (a 2 + b 2) (a 3 + b 3) - W) <;>
        rw [min_eq_right (le_of_not_ge h)] <;> linarith
  · by_cases h : a 2 + b 3 ≤ a 3 + b 2
    · refine ⟨!c,c,by cases c <;> decide,by cases c <;> decide,?_⟩
      cases c <;> change 0 + a 2 + b 3 ≤ W + (min (a 2 + b 3) (a 3 + b 2) - W) <;>
        rw [min_eq_left h] <;> linarith
    · refine ⟨c,!c,by cases c <;> decide,by cases c <;> decide,?_⟩
      cases c <;> change 0 + a 3 + b 2 ≤ W + (min (a 2 + b 3) (a 3 + b 2) - W) <;>
        rw [min_eq_right (le_of_not_ge h)] <;> linarith

#print axioms pair_bits

/-- At one end of the parallel pair the split sum alone suffices.
The construction never uses state zero at that end. -/
theorem split_sum_pair {a b : Fin 4 → ℝ} (ha : PriceBound a)
    (hb : b 1 + b 2 + b 3 ≤ 0) (W : ℝ) :
    ∃ z, PriceBound z ∧ ∀ y : Fin 4 → Bool, Even (∑ i, (y i).toNat) →
      ∃ i j : Bool, Even ((y 0).toNat + (y 1).toNat + i.toNat + j.toNat) ∧
        Even ((y 2).toNat + (y 3).toNat + i.toNat + j.toNat) ∧
        (if i = j then 3*W else 0) + a (cutState ![y 0,y 1,i,j]) +
          b (cutState ![y 2,y 3,i,j]) ≤ W + z (cutState y) :=
  ⟨_,pairPrices_bound ha hb W,pair_bits a b W⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {u v : V}

omit [Fintype V] [Fintype E] in
theorem order_side {S : Finset E} (hc : S.card = 4)
    {a b c d : E} (hs : S = {a,b,c,d}) :
    Function.Injective ![a,b,c,d] ∧ univ.image ![a,b,c,d] = S := by
  have he : univ.image ![a,b,c,d] = S := by
    ext e
    rw [hs,mem_image]
    simp only [mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  refine ⟨?_,he⟩
  have hi : Set.InjOn ![a,b,c,d] ↑(univ : Finset (Fin 4)) :=
    card_image_iff.mp (by rw [he,hc,card_univ,Fintype.card_fin])
  exact fun i j => hi (mem_univ i) (mem_univ j)

omit [Fintype V] in
private theorem two_ports (hq : Quartic g) (hu : u ≠ v) (hV : ∀ w, w = u ∨ w = v) :
    ∃ r s a b c d : E, r ≠ s ∧ star g (some u) ∩ star g (some v) = {r,s} ∧
      Side (star g (some u)) r s a b r s ∧ Side (star g (some v)) r s c d r s ∧
      star g none = {a,b,c,d} := by
  have hh : some u ≠ some v := by simpa using hu
  have hn (w : Option V) : decide (w = some u ∨ w = some v) = !decide (w = none) := by
    cases w with
    | none => simp
    | some w => simp [hV w]
  have ht : star (merge g hh) ⟨some u,hh⟩ = star g none := by
    rw [merge_star g hh,pair_symm g hh]
    ext e
    simp [star,hn]
  have hc : (star g (some u) ∩ star g (some v)).card = 2 := by
    have he := pair_boundary hq hh
    have hs := hq.degree none
    rw [← ht,merge_star g hh,pair_symm g hh,card_filter] at hs
    have hb : boundary g (fun x => decide (x = some u ∨ x = some v)) = 4 := by
      simpa only [boundary,jump,ite_not] using hs
    omega
  obtain ⟨r,s,hrs,hp⟩ := card_eq_two.mp hc
  obtain ⟨hru,hrv⟩ := mem_inter.mp (show r ∈ star g (some u) ∩ star g (some v) by simp [hp])
  obtain ⟨hsu,hsv⟩ := mem_inter.mp (show s ∈ star g (some u) ∩ star g (some v) by simp [hp])
  obtain ⟨a,b,ha⟩ := choose_side (hq.degree _) hrs hru hsu hru hsu hrs
  obtain ⟨c,d,hb⟩ := choose_side (hq.degree _) hrs hrv hsv hrv hsv hrs
  exact ⟨r,s,a,b,c,d,hrs,hp,ha,hb,ht.symm.trans (side_join hh hrs hp ha hb).1⟩

omit [Fintype V] in
private theorem two_connected (h : u ≠ v) (hv : ∀ t, t = u ∨ t = v) {d : E}
    (hd : d ∈ star g (some u) ∩ star g (some v))
    (t : V) {S : Finset E} (hm : d ∈ S) : Connected (interior g t) S := by
  intro f hf i j
  have he : f u = f v := by
    have ht := hf d hm
    rcases star_inter_ends (by simpa using h : some u ≠ some v) hd with ⟨ha,hb⟩|⟨ha,hb⟩
    · simpa [interior,show g d = (some u,some v) from Prod.ext ha hb] using ht
    · simpa [interior,show g d = (some v,some u) from Prod.ext ha hb] using ht.symm
  rcases hv i with rfl|rfl <;> rcases hv j with rfl|rfl <;> simp [he]

/-- Two interior vertices have two parallel edges.
Their prices and the price of one parallel edge give the four new prices. -/
theorem open_prices_two (hq : Quartic g) (hn : Fintype.card V = 2) : OpenPrices g := by
  obtain ⟨u,v,hu,hv⟩ := card_eq_two.mp (show (univ : Finset V).card = 2 from hn)
  have hV : ∀ i, i = u ∨ i = v := fun i => by
    have h := mem_univ i
    rw [hv,mem_insert,mem_singleton] at h
    exact h
  obtain ⟨r,s,a,b,c,d,hrs,hp,ha,hb,hs⟩ := two_ports hq hu hV
  intro w hw C hC
  obtain ⟨h1,h2⟩ := order_side (hq.degree _) ha.edges
  obtain ⟨A,hA,eqA⟩ := (hC u).read h1 h2
  obtain ⟨h3,h4⟩ := order_side (hq.degree _) hb.edges
  obtain ⟨B,hB,eqB⟩ := (hC v).read h3 h4
  obtain ⟨h5,h6⟩ := order_side (hq.degree _) hs
  let W := w r + w s
  let e := ![a,b,c,d]
  refine ⟨fun y => pairPrices A B W (cutState (y ∘ e)),
    ⟨e,h5,h6,_,pairPrices_bound hA hB.1 W,fun _ => rfl⟩,?_⟩
  intro y hy
  have hey : Even (∑ i, ((y ∘ e) i).toNat) :=
    by rw [← h6,sum_image h5.injOn] at hy; exact hy
  obtain ⟨i,j,hi,hj,hp'⟩ := pair_bits A B W (y ∘ e) hey
  let x t := if t = r then i else if t = s then j else y t
  have hr : x r = i := by simp [x]
  have hj' : x s = j := by simp [x,Ne.symm hrs]
  have he (t) (ht : t ∈ star g none) : x t = y t := by
    rw [hs] at ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;>
      simp [x,ha.ar,ha.as',ha.br,ha.bs,hb.ar,hb.as',hb.br,hb.bs]
  have ha' : x a = y a := he _ (by simp [hs])
  have hb' : x b = y b := he _ (by simp [hs])
  have hc' : x c = y c := he _ (by simp [hs])
  have hd' : x d = y d := he _ (by simp [hs])
  have hx : Parity g x := by
    rintro (_|t)
    · rwa [sum_congr rfl (fun d hd => congrArg Bool.toNat (he d hd))]
    rcases hV t with ht|ht
    · rw [ht,ha.edges]
      simpa [ha.ab,ha.ar,ha.as',ha.br,ha.bs,hrs,hr,hj',ha',hb',add_assoc] using
        (show Even ((y a).toNat + (y b).toNat + i.toNat + j.toNat) from hi)
    · rw [ht,hb.edges]
      simpa [hb.ab,hb.ar,hb.as',hb.br,hb.bs,hrs,hr,hj',hc',hd',add_assoc] using
        (show Even ((y c).toNat + (y d).toNat + i.toNat + j.toNat) from hj)
  let m := if w r ≤ w s then r else s
  have hm : m = r ∨ m = s := by unfold m; split <;> simp
  let H : Finset E := if i = j then {m} else ∅
  refine ⟨x,H,hx,he,?_,?_⟩
  · intro t k
    by_cases ij : i = j
    · exact two_connected hu hV (d := m) (by rw [hp]; simpa using hm) t
        (mem_union_right _ (by simp [H,ij]))
    rcases (show i = k ∨ j = k from by revert ij; cases i <;> cases j <;> cases k <;> simp)
      with h|h
    · exact two_connected hu hV (d := r) (by simp [hp]) t
        (mem_union_left _ (by simp [color,hr,h]))
    · exact two_connected hu hV (d := s) (by simp [hp]) t
        (mem_union_left _ (by simp [color,hj',h]))
  · have hm' : 2 * w m ≤ W := by unfold m W; split <;> linarith
    have hw' : W ≤ ∑ t, w t := by
      rw [show W = ∑ t ∈ ({r,s} : Finset E), w t by rw [sum_pair hrs]]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => hw t)
    have hH : 6 * (∑ d ∈ H, w d) ≤ if i = j then 3*W else 0 := by
      unfold H
      split <;> simp
      linarith
    have f1 : x ∘ ![a,b,r,s] = ![(y ∘ e) 0,(y ∘ e) 1,i,j] := by
      funext z
      fin_cases z
      · exact ha'
      · exact hb'
      · exact hr
      · exact hj'
    have f2 : x ∘ ![c,d,r,s] = ![(y ∘ e) 2,(y ∘ e) 3,i,j] := by
      funext z
      fin_cases z
      · exact hc'
      · exact hd'
      · exact hr
      · exact hj'
    rw [hv,sum_pair hu,eqA x (hx _),eqB x (hx _),f1,f2]
    linarith only [hp',hw',hH]

#print axioms open_prices_two
end
end RailBridge.Paired
