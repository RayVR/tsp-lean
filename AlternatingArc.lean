import NamesOnPaths

/-!
# An arc test for two sums of classes

The first bit marks a cycle. A path with two zero bits joins two of its vertices.
For each arc between these vertices the second bit can change from one end to
the other only through contacts with other exterior components.
-/

namespace RailBridge.CycleClasses

open Finset Binary Paired

local notation "𝔽" => ZMod 2

variable {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a b : E → A} {r s : V} {i j p q : E}

/-- The pairs of two incident edges of a cubic vertex share a class. -/
theorem shared_class (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    {v : V} (hc : (star g v).card = 3) (hi : i ∈ star g v) (hp : p ∈ star g v) :
    a i = a p ∨ a i = b p ∨ b i = a p ∨ b i = b p := by
  classical
  by_contra! hn
  let t (z : A) : 𝔽 := if z = a p ∨ z = b p then 1 else 0
  have ti : t (a i) = t (b i) := by simp [t,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2]
  have tp : t (a p) = t (b p) := by simp [t]
  have hne : i ≠ p := by rintro rfl; exact hn.1 rfl
  have ht (e) (he : e ∈ star g v) : t (a e) = t (b e) := by
    by_cases hi' : e = i
    · exact hi'.symm ▸ ti
    by_cases hp' : e = p
    · exact hp'.symm ▸ tp
    have heq : star g v = {e,i,p} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
      · simp [hc,hne,hi',hp']
    have hz := Turns.flow_stars.mp (h t) v
    rw [heq,sum_insert (by simp [hi',hp']),sum_pair hne,ti,tp,
      CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add,add_zero] at hz
    exact (show ∀ x y : 𝔽, x+y = 0 → x = y by decide) _ _ hz
  have := names_at_vertex hd h hc t ht hi hp
  simp [t,hn.1,hn.2.1] at this

private theorem arc_end (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    {v : V} (hc : (star g v).card = 3) (hi : i ∈ star g v) (hp : p ∈ star g v)
    (α β : A → 𝔽) (hx : α (a i) + α (b i) = 1)
    (ha : α (a p) = α (b p)) (hb : β (a p) = β (b p)) :
    (α (a i) + α (a p)) * β (a i) + (α (b i) + α (a p)) * β (b i) =
      β (a i) + β (b i) + β (a p) := by
  have hu : ∀ u v w x y z : 𝔽, u+v = 1 → (u=w ∧ x=z ∨ v=w ∧ y=z) →
      (u+w)*x+(v+w)*y = x+y+z := by decide
  apply hu _ _ _ _ _ _ hx
  rcases shared_class hd h hc hi hp with eq|eq|eq|eq
  · exact .inl (by simp [eq])
  · exact .inl (by rw [eq,ha,hb]; exact ⟨rfl,rfl⟩)
  · exact .inr (by simp [eq])
  · exact .inr (by rw [eq,ha,hb]; exact ⟨rfl,rfl⟩)

/-- The second bits at the ends of an arc differ by the contributions of its exterior edges.
The function t has one value on each component outside the first sum of classes. -/
theorem arc_balance (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    (hc : ∀ v, (star g v).card = 3) (hne : r ≠ s)
    (α β : A → 𝔽) {x y : E → 𝔽}
    (hx : ∀ e, α (a e) + α (b e) = x e) (hy : ∀ e, β (a e) + β (b e) = y e)
    {P : Finset E} (hp : star g r ∩ P = {p}) (hq : star g s ∩ P = {q})
    (he : ∀ v, v ≠ r → v ≠ s → Even (star g v ∩ P).card)
    (hz : ∀ e ∈ P, x e = 0 ∧ y e = 0)
    {U : Finset E} (hi : star g r ∩ U = {i}) (hj : star g s ∩ U = {j})
    (hu : ∀ e ∈ U, x e = 1) (I : Finset V) (f : V → E)
    (hr : r ∉ I) (hs : s ∉ I)
    (hint : ∀ v ∈ I, star g v \ U = {f v})
    (hout : ∀ v ∉ I, v ≠ r → v ≠ s → star g v ∩ U = ∅) :
    ∃ t : E → 𝔽, (∀ v e d, e ∈ star g v → d ∈ star g v → x e = 0 → x d = 0 → t e = t d) ∧
      y i + y j = ∑ v ∈ I, (t (f v) + t p) * y (f v) := by
  let t (e) := α (a e)
  have zero : ∀ c d : 𝔽, c+d = 0 → c = d := by decide
  have ht (v e d) (mem : e ∈ star g v) (md : d ∈ star g v) (hx' : x e = 0) (hd' : x d = 0) :
      t e = t d := by
    have heq := zero _ _ ((hx e).trans hx')
    have heq' := zero _ _ ((hx d).trans hd')
    change α (a e) = α (a d)
    rcases shared_class hd h (hc v) mem md with h'|h'|h'|h'
    · rw [h']
    · rw [h',heq']
    · rw [heq,h']
    · rw [heq,h',heq']
  refine ⟨t,ht,?_⟩
  have ha (e) (hm : e ∈ P) := zero _ _ ((hx e).trans (hz e hm).1)
  have hb (e) (hm : e ∈ P) := zero _ _ ((hy e).trans (hz e hm).2)
  have hap := names_on_arm hd h hc hne hp hq he α ha
  have hbp := names_on_arm hd h hc hne hp hq he β hb
  let w (z : A) := (α z + α (a p)) * β z
  let W (e : E) := w (a e) + w (b e)
  have mip := mem_inter.mp (show p ∈ star g r ∩ P by rw [hp]; simp)
  have miq := mem_inter.mp (show q ∈ star g s ∩ P by rw [hq]; simp)
  have mii := mem_inter.mp (show i ∈ star g r ∩ U by rw [hi]; simp)
  have mij := mem_inter.mp (show j ∈ star g s ∩ U by rw [hj]; simp)
  have wi : W i = y i + β (a p) := by
    rw [← hy i]
    exact arc_end hd h (hc r) mii.1 mip.1 α β ((hx i).trans (hu i mii.2)) (ha p mip.2) (hb p mip.2)
  have wj : W j = y j + β (a p) := by
    simp only [W,w,hap,hbp,← hy j]
    exact arc_end hd h (hc s) mij.1 miq.1 α β ((hx j).trans (hu j mij.2)) (ha q miq.2) (hb q miq.2)
  have inner (v) (hm : v ∈ I) :
      ∑ e ∈ star g v ∩ U, W e = (t (f v) + t p) * y (f v) := by
    have split (z : E → 𝔽) : ∑ e ∈ star g v, z e =
        (∑ e ∈ star g v ∩ U, z e) + z (f v) := by
      rw [add_comm,← sum_singleton (f := z) (f v),← hint v hm,
        ← sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
    have hf := Turns.flow_stars.mp (h α) v
    rw [split] at hf
    have hc2 : (star g v ∩ U).card = 2 := by
      have hc' := card_sdiff_add_card_inter (star g v) U
      rw [hint v hm,card_singleton,hc v] at hc'
      omega
    rw [sum_congr rfl (g := fun _ => 1) (fun e mem =>
        (hx e).trans (hu e (mem_inter.mp mem).2)),sum_const,hc2,two_nsmul,
        CharTwo.add_self_eq_zero,zero_add] at hf
    have hg := Turns.flow_stars.mp (h w) v
    rw [split] at hg
    change (∑ e ∈ star g v ∩ U, W e) + W (f v) = 0 at hg
    rw [zero _ _ hg]
    simp only [W,w,t,← hy (f v),zero _ _ hf,mul_add]
  have hh := sum_stars g (fun e => if e ∈ U then W e else 0)
  have filt (v) : (star g v).filter (fun e => e ∈ U) = star g v ∩ U := by ext; simp
  simp_rw [← sum_filter,filt] at hh
  have hu' := sum_subset (s₁ := insert r (insert s I)) (s₂ := univ) (subset_univ _)
    (f := fun v => ∑ e ∈ star g v ∩ U, W e) (by
      intro v _ hm
      simp at hm
      simp [hout v hm.2.2 hm.1 hm.2.1])
  rw [← hu',sum_insert (by simp [hne,hr]),sum_insert hs,hi,hj,sum_singleton,sum_singleton,
    wi,wj,sum_congr (s₁ := I) rfl inner] at hh
  exact (show ∀ c d b z : 𝔽, c+b+(d+b+z) = 0 → c+d = z by decide) _ _ _ _ hh

#print axioms arc_balance

/-- The two colorings agree along the exterior path and use different colors at its ends.
Every interior spoke with a color change has a path to the first spoke off the red difference.
Then no cover generates the two differences for colors zero and one. -/
theorem tait_arc_obstruction (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    (hc : ∀ v, (star g v).card = 3) (hne : r ≠ s)
    (F Y : E → Fin 3)
    (hproper : ∀ v e d, e ∈ star g v → d ∈ star g v → e ≠ d → F e ≠ F d ∧ Y e ≠ Y d)
    {P : Finset E} (hp : star g r ∩ P = {p}) (hq : star g s ∩ P = {q})
    (he : ∀ v, v ≠ r → v ≠ s → Even (star g v ∩ P).card)
    (hz : ∀ e ∈ P, F e = Y e ∧ F e ≠ 0) (hpq : F p ≠ F q)
    {U : Finset E} (hi : star g r ∩ U = {i}) (hj : star g s ∩ U = {j})
    (hu : ∀ e ∈ U, F e = 0 ↔ Y e ≠ 0) (I : Finset V) (f : V → E)
    (hr : r ∉ I) (hs : s ∉ I)
    (hint : ∀ v ∈ I, star g v \ U = {f v})
    (hout : ∀ v ∉ I, v ≠ r → v ≠ s → star g v ∩ U = ∅)
    (hlink : ∀ v ∈ I, F (f v) ≠ Y (f v) →
      Relation.ReflTransGen (fun e d => (F e = 0 ↔ Y e = 0) ∧ (F d = 0 ↔ Y d = 0) ∧
        ∃ w, e ∈ star g w ∧ d ∈ star g w) p (f v))
    (z : Fin 3 → A → 𝔽)
    (hgen : ∀ c : Fin 3, c ≠ 2 → ∀ e, z c (a e) + z c (b e) =
      (if F e = c then 1 else 0) + (if Y e = c then 1 else 0)) : False := by
  let d (c : Fin 3) (e : E) : 𝔽 :=
    (if F e = c then 1 else 0) + (if Y e = c then 1 else 0)
  have same (c e) (hh : F e = Y e) : d c e = 0 := by simp [d,hh,CharTwo.add_self_eq_zero]
  have diff : ∀ x y : Fin 3, (x = 0 ↔ y ≠ 0) →
      (if x = 0 then (1 : 𝔽) else 0) + (if y = 0 then 1 else 0) = 1 := by decide
  obtain ⟨t,ht,ht'⟩ := arc_balance (x := d 0) (y := d 1) hd h hc hne (z 0) (z 1)
    (hgen 0 (by decide)) (hgen 1 (by decide)) hp hq he
    (fun e hm => ⟨same 0 e (hz e hm).1,same 1 e (hz e hm).1⟩)
    hi hj (fun e hm => diff _ _ (hu e hm)) I f hr hs hint hout
  have off (e) (hh : F e = 0 ↔ Y e = 0) : d 0 e = 0 := by simp [d,hh,CharTwo.add_self_eq_zero]
  have con (e) (hh : Relation.ReflTransGen (fun e d => (F e = 0 ↔ Y e = 0) ∧
      (F d = 0 ↔ Y d = 0) ∧ ∃ w, e ∈ star g w ∧ d ∈ star g w) p e) : t p = t e := by
    induction hh with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨h1,h2,w,h3,h4⟩ := step
      exact ih.trans (ht w _ _ h3 h4 (off _ h1) (off _ h2))
  have zero : d 1 i + d 1 j = 0 := by
    rw [ht']
    apply sum_eq_zero
    intro v hv
    by_cases hy : F (f v) = Y (f v)
    · rw [same 1 _ hy,mul_zero]
    rw [con _ (hlink v hv hy),CharTwo.add_self_eq_zero,zero_mul]
  have ends {v : V} {l k : E} (hl : star g v ∩ U = {l}) (hk : star g v ∩ P = {k}) :
      F k ≠ 0 ∧ d 1 l = if F k = 1 then 0 else 1 := by
    have ml := mem_inter.mp (show l ∈ star g v ∩ U by rw [hl]; simp)
    have mk := mem_inter.mp (show k ∈ star g v ∩ P by rw [hk]; simp)
    obtain ⟨heq,hn⟩ := hz k mk.2
    have hn' : l ≠ k := by
      intro eq
      have bad := hu k (eq ▸ ml.2)
      exact hn (bad.mpr (heq ▸ hn))
    obtain ⟨h1,h2⟩ := hproper v _ _ ml.1 mk.1 hn'
    rw [← heq] at h2
    exact ⟨hn,(show ∀ x y u : Fin 3, (x = 0 ↔ y ≠ 0) → u ≠ 0 → x ≠ u → y ≠ u →
      (if x = 1 then (1 : 𝔽) else 0) + (if y = 1 then 1 else 0) =
        if u = 1 then 0 else 1 by decide) _ _ _ (hu l ml.2) hn h1 h2⟩
  obtain ⟨hn,eq⟩ := ends hi hp
  obtain ⟨hn',eq'⟩ := ends hj hq
  rw [eq,eq'] at zero
  exact hpq ((show ∀ x y : Fin 3, x ≠ 0 → y ≠ 0 →
    (if x = 1 then (0 : 𝔽) else 1) + (if y = 1 then 0 else 1) = 0 → x = y by decide)
      _ _ hn hn' zero)

#print axioms tait_arc_obstruction

end RailBridge.CycleClasses
