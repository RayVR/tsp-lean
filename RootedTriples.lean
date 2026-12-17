import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

namespace RootedTriples

variable {V : Type*}

/-- Local laws for a rooted-triple relation on a finite set. -/
structure Laws (close : V → V → V → Prop) (S : Finset V) : Prop where
  symm : ∀ {a b c}, a ∈ S → b ∈ S → c ∈ S →
    a ≠ b → a ≠ c → b ≠ c → close a b c → close b a c
  total : ∀ {a b c}, a ∈ S → b ∈ S → c ∈ S →
    a ≠ b → a ≠ c → b ≠ c → close a b c ∨ close a c b ∨ close b c a
  excl : ∀ {a b c}, a ∈ S → b ∈ S → c ∈ S →
    a ≠ b → a ≠ c → b ≠ c → close a b c → ¬ close a c b
  law1 : ∀ {a b c d}, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    close a b c → close a c d → close a b d ∧ close b c d
  law2 : ∀ {a b c d}, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    close a b c → close a d c → close b d c

/-- The laws apply to each subset of `S`. -/
theorem Laws.subset {close : V → V → V → Prop} {S T : Finset V}
    (hL : Laws close S) (hTS : T ⊆ S) : Laws close T where
  symm ha hb hc := hL.symm (hTS ha) (hTS hb) (hTS hc)
  total ha hb hc := hL.total (hTS ha) (hTS hb) (hTS hc)
  excl ha hb hc := hL.excl (hTS ha) (hTS hb) (hTS hc)
  law1 ha hb hc hd := hL.law1 (hTS ha) (hTS hb) (hTS hc) (hTS hd)
  law2 ha hb hc hd := hL.law2 (hTS ha) (hTS hb) (hTS hc) (hTS hd)

/-- Only one pair in a triple of three different vertices has the `close` relation. -/
theorem Laws.exactly_one {close : V → V → V → Prop} {S : Finset V} (hL : Laws close S)
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (close a b c ∧ ¬ close a c b ∧ ¬ close b c a) ∨
    (¬ close a b c ∧ close a c b ∧ ¬ close b c a) ∨
    (¬ close a b c ∧ ¬ close a c b ∧ close b c a) := by
  rcases hL.total ha hb hc hab hac hbc with h | h | h
  · exact Or.inl ⟨h, hL.excl ha hb hc hab hac hbc h,
      hL.excl hb ha hc hab.symm hbc hac (hL.symm ha hb hc hab hac hbc h)⟩
  · refine Or.inr (Or.inl ⟨fun habc => hL.excl ha hb hc hab hac hbc habc h, h, ?_⟩)
    intro hbca
    exact hL.excl hc ha hb hac.symm hbc.symm hab
      (hL.symm ha hc hb hac hab hbc.symm h) (hL.symm hb hc ha hbc hab.symm hac.symm hbca)
  · refine Or.inr (Or.inr ⟨fun habc =>
      hL.excl hb ha hc hab.symm hbc hac (hL.symm ha hb hc hab hac hbc habc) h, ?_, h⟩)
    intro hacb
    exact hL.excl hc ha hb hac.symm hbc.symm hab
      (hL.symm ha hc hb hac hab hbc.symm hacb) (hL.symm hb hc ha hbc hab.symm hac.symm h)

private theorem Laws.not_close_rev {close : V → V → V → Prop} {S : Finset V} (hL : Laws close S)
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : close a b c) : ¬ close c b a := by
  intro h'
  exact hL.excl hb ha hc hab.symm hbc hac
    (hL.symm ha hb hc hab hac hbc h) (hL.symm hc hb ha hbc.symm hac.symm hab.symm h')

private theorem Laws.cross_close {close : V → V → V → Prop} {S : Finset V} (hL : Laws close S)
    {a b y z : V} (ha : a ∈ S) (hb : b ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hab : a ≠ b) (hay : a ≠ y) (haz : a ≠ z) (hby : b ≠ y) (hbz : b ≠ z) (hyz : y ≠ z)
    (h1 : close a y b) (h2 : close b z a) : close a y z := by
  rcases hL.total ha hy hz hay haz hyz with h | hazy | hyza
  · exact h
  · have hazb := (hL.law1 ha hz hy hb haz hay hab hyz.symm hbz.symm hby.symm hazy h1).1
    exact False.elim (hL.not_close_rev ha hz hb haz hab hbz.symm hazb h2)
  · have hzya := hL.symm hy hz ha hyz hay.symm haz.symm hyza
    have hzba := hL.symm hb hz ha hbz hab.symm haz.symm h2
    have hbya := hL.law2 hz hb ha hy hbz.symm haz.symm hyz.symm hab.symm hby hay hzba hzya
    exact False.elim (hL.not_close_rev ha hy hb hay hab hby.symm h1 hbya)

private theorem Laws.split_side {close : V → V → V → Prop} {S A B : Finset V} (hL : Laws close S)
    (hA : A ⊆ S) (hB : B ⊆ S) (hdisj : Disjoint A B) {p : V} (hp : p ∈ A)
    (hbase : ∀ y ∈ A, y ≠ p → ∀ z ∈ B, close p y z) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ z ∈ B, close x y z := by
  intro x hx y hy hxy z hz
  have hdisj' := Finset.disjoint_left.mp hdisj
  have hpz : p ≠ z := fun h => hdisj' hp (h ▸ hz)
  have hxz : x ≠ z := fun h => hdisj' hx (h ▸ hz)
  have hyz : y ≠ z := fun h => hdisj' hy (h ▸ hz)
  by_cases hxp : x = p
  · subst hxp
    exact hbase y hy hxy.symm z hz
  · by_cases hyp : y = p
    · subst hyp
      exact hL.symm (hA hp) (hA hx) (hB hz) (Ne.symm hxp) hpz hxz (hbase x hx hxp z hz)
    · exact hL.law2 (hA hp) (hA hx) (hB hz) (hA hy)
        (Ne.symm hxp) hpz (Ne.symm hyp) hxz hxy hyz.symm
        (hbase x hx hxp z hz) (hbase y hy hyp z hz)

/-- Left group for a pair `(a, b)` from a decidable `close` relation. -/
abbrev leftSet [DecidableEq V] (close : V → V → V → Prop) [∀ x, DecidableRel (close x)]
    (S : Finset V) (a b : V) : Finset V :=
  S.filter (fun x => x = a ∨ (x ≠ a ∧ x ≠ b ∧ close a x b))

/-- Each finite set with a minimum of two vertices has a nonempty two-part split. -/
theorem exists_split [DecidableEq V] {close : V → V → V → Prop} [∀ x, DecidableRel (close x)]
    {S : Finset V} (hL : Laws close S) (hcard : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      let L := S.filter (fun x => x = a ∨ (x ≠ a ∧ x ≠ b ∧ close a x b))
      let R := S \ L
      L.Nonempty ∧ R.Nonempty ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∀ z ∈ R, close x y z) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∀ z ∈ L, close x y z) := by
  obtain ⟨a, ha, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hT : (S.erase a).Nonempty := ⟨b₀, Finset.mem_erase.mpr ⟨hab₀.symm, hb₀⟩⟩
  obtain ⟨b, hbT, hmax⟩ := Finset.exists_max_image (S.erase a)
    (fun y => (leftSet close S a y).card) hT
  obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hbT
  have hab : a ≠ b := hba.symm
  refine ⟨a, ha, b, hb, hab, ?_⟩
  dsimp only
  set L := S.filter (fun x => x = a ∨ (x ≠ a ∧ x ≠ b ∧ close a x b))
  set R := S \ L
  have haL : a ∈ L := Finset.mem_filter.mpr ⟨ha, Or.inl rfl⟩
  have hbL : b ∉ L := by
    intro h
    rcases (Finset.mem_filter.mp h).2 with rfl | ⟨_, hbb, _⟩
    · exact hba rfl
    · exact hbb rfl
  have hbR : b ∈ R := Finset.mem_sdiff.mpr ⟨hb, hbL⟩
  have hno : ∀ z ∈ S, z ≠ a → z ≠ b → ¬ close a b z := by
    intro z hz hza hzb habz
    have hsub : L ⊆ leftSet close S a z := by
      intro x hx
      obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
      rcases hxp with rfl | ⟨hxa, hxb, haxb⟩
      · exact Or.inl rfl
      · have hxz : x ≠ z := by
          rintro rfl
          exact hL.excl ha hb hz hab hza.symm hzb.symm habz haxb
        exact Or.inr ⟨hxa, hxz,
          (hL.law1 ha hxS hb hz hxa.symm hab hza.symm hxb hxz hzb.symm haxb habz).1⟩
    have hbz_mem : b ∈ leftSet close S a z :=
      Finset.mem_filter.mpr ⟨hb, Or.inr ⟨hba, hzb.symm, habz⟩⟩
    have hlt : L.card < (leftSet close S a z).card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨b, hbz_mem, hbL⟩)
    exact not_lt_of_ge (hmax z (Finset.mem_erase.mpr ⟨hza, hz⟩)) hlt
  have hR_close : ∀ z ∈ R, z ≠ b → close b z a := by
    intro z hz hzb
    obtain ⟨hzS, hzL⟩ := Finset.mem_sdiff.mp hz
    have hza : z ≠ a := fun h => hzL (h ▸ haL)
    have hnazb : ¬ close a z b := fun h => hzL (Finset.mem_filter.mpr ⟨hzS, Or.inr ⟨hza, hzb, h⟩⟩)
    rcases hL.total ha hb hzS hab hza.symm hzb.symm with habz | hazb | hbza
    · exact False.elim (hno z hzS hza hzb habz)
    · exact False.elim (hnazb hazb)
    · exact hbza
  have hL_sub : L ⊆ S := Finset.filter_subset _ S
  have hR_sub : R ⊆ S := Finset.sdiff_subset
  have hdisj : Disjoint L R := disjoint_sdiff_self_right
  have haLR : ∀ y ∈ L, y ≠ a → ∀ z ∈ R, close a y z := by
    intro y hy hya z hz
    obtain ⟨hyS, hyp⟩ := Finset.mem_filter.mp hy
    rcases hyp with rfl | ⟨_, hyb, hayb⟩
    · exact False.elim (hya rfl)
    · by_cases hzb : z = b
      · subst hzb
        exact hayb
      · have hzS : z ∈ S := hR_sub hz
        have hza : z ≠ a := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ haL)
        have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hy)
        exact hL.cross_close ha hb hyS hzS hab hya.symm hza.symm hyb.symm (Ne.symm hzb) hyz
          hayb (hR_close z hz hzb)
  have hbRL : ∀ y ∈ R, y ≠ b → ∀ z ∈ L, close b y z := by
    intro y hy hyb z hz
    have hbya := hR_close y hy hyb
    by_cases hza : z = a
    · subst hza
      exact hbya
    · obtain ⟨hzS, hzp⟩ := Finset.mem_filter.mp hz
      rcases hzp with rfl | ⟨_, hzb, hazb⟩
      · exact False.elim (hza rfl)
      · have hyS : y ∈ S := hR_sub hy
        have hya : y ≠ a := fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ haL)
        have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hz)
        exact hL.cross_close hb ha hyS hzS hba hyb.symm hzb.symm hya.symm (Ne.symm hza) hyz
          hbya hazb
  refine ⟨⟨a, haL⟩, ⟨b, hbR⟩,
    hL.split_side hL_sub hR_sub hdisj haL haLR,
    hL.split_side hR_sub hL_sub hdisj.symm hbR hbRL⟩

#print axioms Laws.subset
#print axioms Laws.exactly_one
#print axioms exists_split

end RootedTriples
