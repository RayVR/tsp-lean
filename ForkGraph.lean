import StarPrices

/-!
# Replace a vertex by two edges

Number the edges at v from zero to three.
Connect the other endpoints in pairs zero and one, and two and three.
The first edge of the new pair has index `false`.
All other edges keep their endpoints.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- Each incident edge has an index. The other ends can coincide. -/
structure Incidences (g : E → V × V) (v : V) (p : Fin 4 → E) (a : Fin 4 → Rest v) : Prop where
  distinct : Function.Injective p
  image : univ.image p = star g v
  ends : ∀ i, g (p i) = (v,(a i).val) ∨ g (p i) = ((a i).val,v)

/-- A vertex with four different neighbors. -/
structure Arms (g : E → V × V) (v : V) (p : Fin 4 → E) (a : Fin 4 → Rest v) : Prop
    extends Incidences g v p a where
  simple : Function.Injective a

abbrev Keep (g : E → V × V) (v : V) :=
  {e : E // (g e).1 ≠ v ∧ (g e).2 ≠ v}

abbrev Smaller (g : E → V × V) (v : V) := Bool ⊕ Keep g v

def smooth (g : E → V × V) (a : Fin 4 → Rest v) : Smaller g v → Rest v × Rest v
  | .inl false => (a 0, a 1)
  | .inl true => (a 2, a 3)
  | .inr d => (⟨(g d.val).1,d.property.1⟩,⟨(g d.val).2,d.property.2⟩)

def collapse (g : E → V × V) (v : V) (p : Fin 4 → E) (e : E) : Smaller g v :=
  if h : (g e).1 ≠ v ∧ (g e).2 ≠ v then .inr ⟨e,h⟩
  else .inl (decide (e = p 2 ∨ e = p 3))

theorem Incidences.at_arm (h : Incidences g v p a) (i) :
    collapse g v p (p i) = .inl (decide (i = 2 ∨ i = 3)) := by
  rcases h.ends i with hi | hi <;> simp [collapse,hi,h.distinct.eq_iff]

omit [Fintype E] in
theorem collapse_keep (p : Fin 4 → E) (d : Keep g v) :
    collapse g v p d.val = .inr d := by
  simp [collapse,d.property]

theorem Arms.incident (h : Arms g v p a) (i) (w : Rest v) :
    p i ∈ star g w.val ↔ a i = w := by
  rcases h.ends i with he|he <;> simp [star,he,Ne.symm w.property,Subtype.ext_iff]

theorem Incidences.cases (h : Incidences g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2) (e : E) :
    (∃ d : Keep g v, d.val = e) ∨ ∃ i, p i = e := by
  by_cases he : e ∈ star g v
  · rw [← h.image] at he
    exact Or.inr (by simpa using he)
  refine Or.inl ⟨⟨e,?_⟩,rfl⟩
  have hs := hl e
  by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v <;>
    simp_all only [star,mem_filter,mem_univ,true_and,h1,h2,ne_eq,decide_true,decide_false,
      not_false_eq_true,not_true_eq_false,Bool.true_eq_false,Bool.false_eq_true,and_self]

theorem Arms.local_inj (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2) (w : Rest v) :
    Set.InjOn (collapse g v p) ↑(star g w.val) := by
  intro e he f hf heq
  change e ∈ star g w.val at he
  change f ∈ star g w.val at hf
  rcases h.cases hl e with ⟨d,rfl⟩|⟨i,rfl⟩ <;>
    rcases h.cases hl f with ⟨d',rfl⟩|⟨j,rfl⟩ <;>
    simp only [collapse_keep,h.at_arm,Sum.inr.injEq,reduceCtorEq] at heq
  · exact congrArg Subtype.val heq
  · exact congrArg p (h.simple (((h.incident i w).mp he).trans ((h.incident j w).mp hf).symm))

omit [DecidableEq E] in
theorem keep_star (a : Fin 4 → Rest v) (w : Rest v) (d : Keep g v) :
    Sum.inr d ∈ star (smooth g a) w ↔ d.val ∈ star g w.val := by
  simp [star,smooth,Subtype.ext_iff]

theorem Arms.local_image (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2) (w : Rest v) :
    (star g w.val).image (collapse g v p) = star (smooth g a) w := by
  ext e
  rw [mem_image]
  constructor
  · rintro ⟨d,hd,rfl⟩
    rcases h.cases hl d with ⟨d,rfl⟩ | ⟨i,rfl⟩
    · rwa [collapse_keep,keep_star]
    rw [h.at_arm,← (h.incident i w).mp hd]
    fin_cases i <;> simp [star,smooth,h.simple.eq_iff]
  · intro he
    rcases e with b | d
    · cases b
      · by_cases hw : a 0 = w
        · exact ⟨p 0,(h.incident 0 w).mpr hw,h.at_arm 0⟩
        have hh : a 1 = w := by
          by_contra hh
          simp [star,smooth,hw,hh] at he
        exact ⟨p 1,(h.incident 1 w).mpr hh,h.at_arm 1⟩
      · by_cases hw : a 2 = w
        · exact ⟨p 2,(h.incident 2 w).mpr hw,h.at_arm 2⟩
        have hh : a 3 = w := by
          by_contra hh
          simp [star,smooth,hw,hh] at he
        exact ⟨p 3,(h.incident 3 w).mpr hh,h.at_arm 3⟩
    · exact ⟨d.val,(keep_star a w d).mp he,collapse_keep _ _⟩

theorem Incidences.sum (h : Incidences g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {M : Type} [AddCommMonoid M] (f : E → M) :
    ∑ e, f e = ∑ i, f (p i) + ∑ d : Keep g v, f d.val := by
  rw [← sum_add_sum_compl (star g v)]
  congr 1
  · rw [← h.image,sum_image h.distinct.injOn]
  symm
  refine sum_bij (fun d _ => d.val) ?_ ?_ ?_ (by intros; rfl)
  · intro d _
    simp [star,d.property]
  · exact fun d _ d' _ he => Subtype.ext he
  · intro e he
    rcases h.cases hl e with ⟨d,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨d,mem_univ _,rfl⟩
    · exact (mem_compl.mp he (h.image ▸ mem_image_of_mem p (mem_univ i))).elim

omit [DecidableEq E] in
theorem other_end_of_star {d : E} (hi : d ∈ star g v) :
    ∃ a : Rest v, g d = (v,a.val) ∨ g d = (a.val,v) := by
  by_cases h1 : (g d).1 = v
  · exact ⟨⟨(g d).2,by simpa [star,h1] using hi⟩,Or.inl (Prod.ext h1 rfl)⟩
  have h2 : (g d).2 = v := by simpa [star,h1] using hi
  exact ⟨⟨(g d).1,h1⟩,Or.inr (Prod.ext rfl h2)⟩

theorem arms_of_simple (hs : ∀ u v : V, u ≠ v → (star g u ∩ star g v).card ≤ 1)
    (hp : Function.Injective p) (he : univ.image p = star g v) :
    ∃ a, Arms g v p a := by
  choose a ha using fun i => other_end_of_star
    (show p i ∈ star g v by rw [← he]; exact mem_image_of_mem p (mem_univ i))
  refine ⟨a,⟨hp,he,ha⟩,?_⟩
  have hi (i) : p i ∈ star g v ∩ star g (a i).val := by
    refine mem_inter.mpr ⟨he ▸ mem_image_of_mem p (mem_univ i),?_⟩
    rcases ha i with hi | hi <;> simp [star,hi,Ne.symm (a i).property]
  intro i j hij
  exact hp (card_le_one.mp (hs v (a i).val (Ne.symm (a i).property))
    _ (hi i) _ (hij.symm ▸ hi j))

theorem Arms.degree (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : Quartic g) (w : Rest v) : (star (smooth g a) w).card = 4 := by
  rw [← h.local_image hl,card_image_of_injOn (h.local_inj hl w),hg.degree]

def putAt (f : Rest v → Bool) (b : Bool) (w : V) : Bool :=
  if h : w ≠ v then f ⟨w,h⟩ else b

theorem putAt_val (f : Rest v → Bool) (b : Bool) (w : Rest v) :
    putAt f b w.val = f w := by simp [putAt,w.property]

theorem Incidences.cut (h : Incidences g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (f : Rest v → Bool) (b : Bool) :
    boundary g (putAt f b) + jump (f (a 0)) (f (a 1)) + jump (f (a 2)) (f (a 3)) =
    boundary (smooth g a) f + ∑ i, jump b (f (a i)) := by
  have harm (i) : jump (putAt f b (g (p i)).1) (putAt f b (g (p i)).2) = jump b (f (a i)) := by
    rcases h.ends i with he|he <;> simp [he,putAt,(a i).property,jump,eq_comm]
  have hd (d : Keep g v) :
      jump (putAt f b (g d.val).1) (putAt f b (g d.val).2) =
      jump (f (smooth g a (.inr d)).1) (f (smooth g a (.inr d)).2) := by
    simp [putAt,d.property,smooth]
  unfold boundary
  rw [h.sum hl,Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [harm,hd,smooth]
  ac_rfl

theorem Incidences.pair_cost : ∀ x y z t : Bool, ∃ b : Bool,
    jump b x + jump b y + jump b z + jump b t ≤ jump x y + jump z t ∨
    (jump b x + jump b y + jump b z + jump b t ≤ 2 ∧ x = y ∧ z = t ∧ x ≠ z) := by
  unfold jump
  decide

variable [Fintype V]

omit [DecidableEq E] in
theorem six_pairs (h6 : SixCuts g) (F : V → Bool) (x y z t : V)
    (hxy : x ≠ y) (hzt : z ≠ t) (hx : F x = F y) (hz : F z = F t) (hne : F x ≠ F z) :
    6 ≤ boundary g F := by
  let S := univ.filter fun w => F w = true
  have two (u v) (huv : u ≠ v) (h : F u = F v) :
      (F u = true → 2 ≤ S.card) ∧ (F u = false → 2 ≤ Sᶜ.card) := by
    constructor <;> intro hu <;> rw [← card_pair huv] <;>
      apply card_le_card <;> simp [insert_subset_iff,singleton_subset_iff,S,← h,hu]
  have H : 2 ≤ S.card ∧ 2 ≤ Sᶜ.card := by
    have a := two x y hxy hx
    have b := two z t hzt hz
    cases h1 : F x <;> cases h2 : F z <;> simp [h1,h2] at hne a b <;> exact ⟨‹_›,‹_›⟩
  simpa [S] using h6 S H.1 H.2

/-- Each split preserves four-edge connectivity. Only a cut between the two pairs can decrease in size.
That cut has two or more vertices on each side. -/
theorem Arms.quartic (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : Quartic g) (h6 : SixCuts g) : Quartic (smooth g a) := by
  refine ⟨h.degree hl hg,?_⟩
  rintro f ⟨i,j,hij⟩
  obtain ⟨b,hb⟩ := Incidences.pair_cost (f (a 0)) (f (a 1)) (f (a 2)) (f (a 3))
  have hc := h.cut hl f b
  rw [Fin.sum_univ_four] at hc
  rcases hb with hle|⟨hle,h01,h23,h02⟩
  · have hn : PathSubtour.Nonconstant (putAt f b) :=
      ⟨i.val,j.val,by simpa only [putAt_val] using hij⟩
    have := hg.cuts _ hn
    omega
  · have hh := six_pairs h6 (putAt f b) (a 0).val (a 1).val (a 2).val (a 3).val
      (fun he => absurd (h.simple (Subtype.ext he)) (by decide))
      (fun he => absurd (h.simple (Subtype.ext he)) (by decide))
      (by simpa only [putAt_val] using h01)
      (by simpa only [putAt_val] using h23)
      (by simpa only [putAt_val] using h02)
    omega

#print axioms Arms.quartic

omit [Fintype V] in
theorem Arms.loopless (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    ∀ e, (smooth g a e).1 ≠ (smooth g a e).2 := by
  rintro ((_ | _) | d)
  · exact h.simple.ne (by decide : (0 : Fin 4) ≠ 1)
  · exact h.simple.ne (by decide : (2 : Fin 4) ≠ 3)
  · exact fun he => hl d.val (congrArg Subtype.val he)

/-- Every proper four-edge cut separates the two new edges. It crosses neither edge. -/
theorem Arms.four_cut (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (S : Finset (Rest v)) (hs : 2 ≤ S.card) (ht : 2 ≤ Sᶜ.card)
    (hc : boundary (smooth g a) (fun w => decide (w ∈ S)) = 4) :
    (a 0 ∈ S ↔ a 1 ∈ S) ∧ (a 2 ∈ S ↔ a 3 ∈ S) ∧ (a 0 ∈ S ↔ a 2 ∉ S) := by
  let f (w : Rest v) := decide (w ∈ S)
  obtain ⟨b,hb⟩ := Incidences.pair_cost (f (a 0)) (f (a 1)) (f (a 2)) (f (a 3))
  rcases hb with hb|⟨_,h01,h23,h02⟩
  · obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hs
    obtain ⟨k,hk,l,hℓ,hkl⟩ := one_lt_card.mp ht
    have hbig := six_pairs h6 (putAt f b) i.val j.val k.val l.val
      (fun he => hij (Subtype.ext he)) (fun he => hkl (Subtype.ext he))
      (by simp [putAt_val,f,hi,hj])
      (by simp [putAt_val,f,mem_compl.mp hk,mem_compl.mp hℓ])
      (by simp [putAt_val,f,hi,mem_compl.mp hk])
    have hsum := h.cut hl f b
    change boundary (smooth g a) f = 4 at hc
    rw [Fin.sum_univ_four] at hsum
    omega
  · simp only [f,decide_eq_decide] at h01 h23 h02
    refine ⟨h01,h23,?_⟩
    by_cases hx : a 0 ∈ S <;> by_cases hy : a 2 ∈ S <;> simp [hx,hy] at h02 ⊢

/-- The converse for the restoration. A proper four-edge cut of the smaller
graph gains two edges. A cut with the new vertex and one neighbor on one
side has at least three crossing arms. -/
theorem Arms.six_of_four (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hq : Quartic (smooth g a))
    (hc : ∀ S : Finset (Rest v), 2 ≤ S.card → 2 ≤ Sᶜ.card →
      boundary (smooth g a) (fun w => decide (w ∈ S)) = 4 →
      (a 0 ∈ S ↔ a 1 ∈ S) ∧ (a 2 ∈ S ↔ a 3 ∈ S) ∧ (a 0 ∈ S ↔ a 2 ∉ S)) :
    SixCuts g := by
  have aux (T : Finset V) (hv : v ∈ T) (ht : 2 ≤ T.card) (hc' : 2 ≤ Tᶜ.card) :
      6 ≤ boundary g (fun w => decide (w ∈ T)) := by
    let S := univ.filter fun w : Rest v => w.val ∈ T
    let f (w : Rest v) := decide (w ∈ S)
    have he : (fun w => decide (w ∈ T)) = putAt f true := by
      funext w
      by_cases hw : w = v <;> simp [putAt,hw,f,S,hv]
    rw [he]
    obtain ⟨i,hi,hiv⟩ := exists_ne_of_one_lt_card ht v
    have hi' : (⟨i,hiv⟩ : Rest v) ∈ S := by simp [S,hi]
    obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp hc'
    have hjv : j ≠ v := fun he => mem_compl.mp hj (he.symm ▸ hv)
    have hkv : k ≠ v := fun he => mem_compl.mp hk (he.symm ▸ hv)
    have hj' : (⟨j,hjv⟩ : Rest v) ∉ S := by simp [S,mem_compl.mp hj]
    have hk' : (⟨k,hkv⟩ : Rest v) ∉ S := by simp [S,mem_compl.mp hk]
    have hsc : 2 ≤ Sᶜ.card := one_lt_card.mpr
      ⟨_,mem_compl.mpr hj',_,mem_compl.mpr hk',fun he => hjk (congrArg Subtype.val he)⟩
    have h4 := hq.cuts f ⟨⟨i,hiv⟩,⟨j,hjv⟩,by simp [f,hi',hj']⟩
    have hsum := h.cut hl f true
    rw [Fin.sum_univ_four] at hsum
    by_contra! hbad
    have key : ∀ x y z t : Bool,
        jump true x + jump true y + jump true z + jump true t ≤
          jump x y + jump z t + 1 →
        ((x = true ∨ y = true) ∧ (z = true ∨ t = true)) ∧
        jump true x + jump true y + jump true z + jump true t = jump x y + jump z t := by
      decide
    obtain ⟨hp,hjumps⟩ := key (f (a 0)) (f (a 1)) (f (a 2)) (f (a 3)) (by omega)
    have htwo (i j) (hne : i ≠ j) (hi : f (a i) = true) (hj : f (a j) = true) :
        2 ≤ S.card := one_lt_card.mpr
      ⟨_,of_decide_eq_true hi,_,of_decide_eq_true hj,h.simple.ne hne⟩
    have hs : 2 ≤ S.card := by
      rcases hp with ⟨hx|hx,hy|hy⟩ <;> exact htwo _ _ (by decide) hx hy
    obtain ⟨n,hn⟩ := cut_even hq S
    change boundary (smooth g a) f = n + n at hn
    obtain ⟨h01,h23,h02⟩ := hc S hs hsc (show boundary (smooth g a) f = 4 by omega)
    simp only [f,decide_eq_true_eq,← h01,← h23,h02,or_self] at hp
    exact hp.1 hp.2
  intro T ht hc'
  by_cases hv : v ∈ T
  · exact aux T hv ht hc'
  have hh := aux Tᶜ (mem_compl.mpr hv) hc' (by simpa)
  simpa [boundary,jump] using hh

#print axioms Arms.four_cut
#print axioms Arms.six_of_four
end
end RailBridge.Paired
