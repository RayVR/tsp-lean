import Prescribed.Interval
import Prescribed.Erase

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V}

def orientedGates (g : E → V × V) (r x y : V) :
    Finset (Finset V × Finset V × Finset V) :=
  univ.filter fun z => GateCut g r z.1 z.2.1 z.2.2 ∧ y ∈ z.1 ∧ x ∈ z.2.2

theorem mem_orientedGates {z : Finset V × Finset V × Finset V} :
    z ∈ orientedGates g r x y ↔
      GateCut g r z.1 z.2.1 z.2.2 ∧ y ∈ z.1 ∧ x ∈ z.2.2 := by
  simp [orientedGates]

omit [Fintype V] in
private theorem strict_near_of_left
    {Q K A : Finset V} (hsize : K.card = 2) (hdisj : Disjoint Q K)
    (hsub : Q ∪ K ⊆ A) : Q ⊂ A := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left.trans hsub, ?_⟩
  intro hQA
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < K.card by rw [hsize]; decide)
  exact disjoint_left.mp hdisj (hQA ▸ hsub (mem_union_right _ hk)) hk

theorem orientedGates_trichotomy
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {s t : Finset V × Finset V × Finset V}
    (hs : s ∈ orientedGates g r x y) (ht : t ∈ orientedGates g r x y) :
    s.1 = t.1 ∨ s.1 ⊂ t.1 ∨ t.1 ⊂ s.1 := by
  obtain ⟨hsg, hsy, hsx⟩ := mem_orientedGates.mp hs
  obtain ⟨htg, hty, htx⟩ := mem_orientedGates.mp ht
  rcases hsg.chain htg hg h6 hn hl hsy hty hsx htx with heq | hst | hts
  · exact Or.inl heq.1
  · exact Or.inr (Or.inl (strict_near_of_left hsg.size hsg.nq hst.1))
  · exact Or.inr (Or.inr (strict_near_of_left htg.size htg.nq hts.1))

theorem orientedGates_eq_of_near_eq
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {s t : Finset V × Finset V × Finset V}
    (hs : s ∈ orientedGates g r x y) (ht : t ∈ orientedGates g r x y)
    (hnear : s.1 = t.1) : s = t := by
  obtain ⟨hsg, hsy, hsx⟩ := mem_orientedGates.mp hs
  obtain ⟨htg, hty, htx⟩ := mem_orientedGates.mp ht
  rcases hsg.chain htg hg h6 hn hl hsy hty hsx htx with heq | hst | hts
  · rcases heq with ⟨hQ, hK, hP⟩
    rcases s with ⟨Q, K, P⟩
    rcases t with ⟨A, L, B⟩
    simp only at hQ hK hP ⊢
    subst A
    subst L
    subst B
    rfl
  · have hss := strict_near_of_left hsg.size hsg.nq hst.1
    exact (hss.ne hnear).elim
  · have hss := strict_near_of_left htg.size htg.nq hts.1
    exact (hss.ne hnear.symm).elim

theorem exists_max_orientedGate
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hne : (orientedGates g r x y).Nonempty) :
    ∃ m ∈ orientedGates g r x y, ∀ s ∈ orientedGates g r x y, s.1 ⊆ m.1 := by
  obtain ⟨m, hm, hmax⟩ := exists_max_image (orientedGates g r x y) (fun z => z.1.card) hne
  refine ⟨m, hm, ?_⟩
  intro s hs
  rcases orientedGates_trichotomy hg h6 hn hl hs hm with heq | hsm | hms
  · exact heq.le
  · exact hsm.subset
  · have := hmax s hs
    exact (not_lt_of_ge this (card_lt_card hms)).elim

def predecessors (g : E → V × V) (r x y : V)
    (m : Finset V × Finset V × Finset V) :=
  (orientedGates g r x y).filter fun s => s.1 ⊂ m.1

theorem mem_predecessors
    {m s : Finset V × Finset V × Finset V} :
    s ∈ predecessors g r x y m ↔ s ∈ orientedGates g r x y ∧ s.1 ⊂ m.1 := by
  simp [predecessors]

theorem exists_max_predecessor
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {m : Finset V × Finset V × Finset V}
    (hne : (predecessors g r x y m).Nonempty) :
    ∃ p ∈ predecessors g r x y m,
      ∀ s ∈ predecessors g r x y m, s.1 ⊆ p.1 := by
  obtain ⟨p, hp, hmax⟩ := exists_max_image (predecessors g r x y m)
    (fun z => z.1.card) hne
  refine ⟨p, hp, ?_⟩
  intro s hs
  have hsG := (mem_predecessors.mp hs).1
  have hpG := (mem_predecessors.mp hp).1
  rcases orientedGates_trichotomy hg h6 hn hl hsG hpG with heq | hsp | hps
  · exact heq.le
  · exact hsp.subset
  · have := hmax s hs
    exact (not_lt_of_ge this (card_lt_card hps)).elim

def RoutedTo (g : E → V × V) (r x y : V)
    (m : Finset V × Finset V × Finset V) : Prop :=
  ∃ a w l, ({a, w} : Finset V) = m.2.1 ∧
    l.Nodup ∧ l.Chain' (Touch g) ∧ l.head? = some y ∧ l.getLast? = some a ∧
    (∀ v ∈ l, v ∈ insert a m.1) ∧
    (∃ u ∈ l, u ∈ m.1 ∧ Touch g w u) ∧
    (∀ v ∈ l, v ≠ r ∧ v ≠ x) ∧
    ∀ s ∈ orientedGates g r x y, s.1 ⊂ m.1 →
      ∃ a w, ({a, w} : Finset V) = s.2.1 ∧
        ∃ (d : List V) (t : V) (e : List V),
          l = d ++ a :: t :: e ∧ (∀ z ∈ d, z ∈ s.1) ∧ t ∈ s.2.2 ∧
            ∃ u ∈ d, Touch g w u

theorem no_predecessor_of_minimal
    {m : Finset V × Finset V × Finset V}
    (hmin : ∀ s ∈ orientedGates g r x y, m.1 ⊆ s.1) :
    ¬ (predecessors g r x y m).Nonempty := by
  intro hne
  obtain ⟨s, hs⟩ := hne
  obtain ⟨hsG, hsm⟩ := mem_predecessors.mp hs
  exact hsm.not_subset (hmin s hsG)

theorem GateCut.routedTo_of_no_predecessor
    (h : GateCut g r Q K P) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V) (hy : y ∈ Q) (hxP : x ∈ P)
    (hmin : ¬ (predecessors g r x y (Q, K, P)).Nonempty) :
    RoutedTo g r x y (Q, K, P) := by
  obtain ⟨p, q, hpq, hK⟩ := card_eq_two.mp h.size
  have hp : GateCut g r Q {p, q} P := hK.symm ▸ h
  obtain ⟨a, w, haw, l, hnodup, hchain, hhead, hlast, hstay, u, hul, huQ, hwu⟩ :=
    hp.route_near_pair hg hl h6 hn hy
  have haK : a ∈ K := by
    rw [hK, ← haw]
    exact mem_insert_self a {w}
  refine ⟨a, w, l, haw.trans hK.symm, hnodup, hchain, hhead, hlast,
    ?_, ⟨u, hul, huQ, hwu⟩, ?_, ?_⟩
  · exact hstay
  · intro v hvl
    rcases mem_insert.mp (hstay v hvl) with hva | hvQ
    · subst v
      exact ⟨fun har ↦ h.rk (har.symm ▸ haK),
        fun hax ↦ disjoint_left.mp h.fq hxP (hax.symm ▸ haK)⟩
    · exact ⟨fun hvr ↦ h.rn (hvr.symm ▸ hvQ),
        fun hvx ↦ disjoint_left.mp h.nf hvQ (hvx ▸ hxP)⟩
  · intro s hs hsm
    exact (hmin ⟨s, mem_predecessors.mpr ⟨hs, hsm⟩⟩).elim

theorem predecessor_eq_or_predecessor
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {m p s : Finset V × Finset V × Finset V}
    (hp : p ∈ predecessors g r x y m)
    (hmax : ∀ t ∈ predecessors g r x y m, t.1 ⊆ p.1)
    (hs : s ∈ orientedGates g r x y) (hsm : s.1 ⊂ m.1) :
    s = p ∨ s ∈ predecessors g r x y p := by
  have hsPred : s ∈ predecessors g r x y m := mem_predecessors.mpr ⟨hs, hsm⟩
  have hsp := hmax s hsPred
  by_cases heq : s.1 = p.1
  · exact Or.inl (orientedGates_eq_of_near_eq hg h6 hn hl hs
      (mem_predecessors.mp hp).1 heq)
  · exact Or.inr (mem_predecessors.mpr ⟨hs, Finset.ssubset_iff_subset_ne.mpr ⟨hsp, heq⟩⟩)

theorem predecessor_sides
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {m p : Finset V × Finset V × Finset V}
    (hm : m ∈ orientedGates g r x y)
    (hp : p ∈ predecessors g r x y m) :
    p.1 ∪ p.2.1 ⊆ m.1 ∧ m.2.2 ∪ m.2.1 ⊆ p.2.2 := by
  obtain ⟨hmg, hmy, hmx⟩ := mem_orientedGates.mp hm
  obtain ⟨hpG, hpm⟩ := mem_predecessors.mp hp
  obtain ⟨hpg, hpy, hpx⟩ := mem_orientedGates.mp hpG
  rcases hpg.chain hmg hg h6 hn hl hpy hmy hpx hmx with heq | hpm' | hmp
  · exact (hpm.ne heq.1).elim
  · exact hpm'
  · exact (hpm.not_subset (subset_union_left.trans hmp.1)).elim

theorem routedTo_of_max_predecessor
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {m p : Finset V × Finset V × Finset V}
    (hm : m ∈ orientedGates g r x y)
    (hp : p ∈ predecessors g r x y m)
    (hmax : ∀ s ∈ predecessors g r x y m, s.1 ⊆ p.1)
    (hr : RoutedTo g r x y p) : RoutedTo g r x y m := by
  rcases m with ⟨Q, K, P⟩
  rcases p with ⟨Q₀, K₀, P₀⟩
  simp only at hm hp hmax hr ⊢
  obtain ⟨h, hyQ, hxP⟩ := mem_orientedGates.mp hm
  obtain ⟨hpG, hQ₀Q⟩ := mem_predecessors.mp hp
  obtain ⟨h₀, hyQ₀, hxP₀⟩ := mem_orientedGates.mp hpG
  obtain ⟨s, b, d, hsb, hdN, hdC, hdH, hdL, hdStay, hwit, hdAvoid, hdPred⟩ := hr
  change GateCut g r Q K P at h
  change y ∈ Q at hyQ
  change x ∈ P at hxP
  change GateCut g r Q₀ K₀ P₀ at h₀
  change y ∈ Q₀ at hyQ₀
  change x ∈ P₀ at hxP₀
  change ({s, b} : Finset V) = K₀ at hsb
  change ∀ v ∈ d, v ∈ insert s Q₀ at hdStay
  change ∀ t ∈ orientedGates g r x y, t.1 ⊂ Q₀ → _ at hdPred
  obtain ⟨u₀, hu₀d, hu₀Q, hbu₀⟩ := hwit
  change u₀ ∈ Q₀ at hu₀Q
  obtain ⟨p, q, hpq, hK⟩ := card_eq_two.mp h.size
  change K = ({p, q} : Finset V) at hK
  have h' : GateCut g r Q {p, q} P := hK.symm ▸ h
  have h₀' : GateCut g r Q₀ {s, b} P₀ := hsb ▸ h₀
  have hsides := predecessor_sides hg h6 hn hl hm hp
  have hside₁ : Q₀ ∪ {s, b} ⊆ Q := by simpa [hsb] using hsides.1
  have hside₂ : P ∪ {p, q} ⊆ P₀ := by
    have hs := hsides.2
    change P ∪ K ⊆ P₀ at hs
    rwa [hK] at hs
  obtain ⟨a, w, haw, c, hcN, hcC, hcH, hcL, hcStay, u, huc, huI, hwu⟩ :=
    h'.route_interval_pair h₀' hg hl h6 hn hside₁ hside₂
  have hcNe : c ≠ [] := by
    intro hc0
    simp [hc0] at hcH
  obtain ⟨c₀, c, rfl⟩ := List.exists_cons_of_ne_nil hcNe
  simp only [List.head?_cons, Option.some.injEq] at hcH
  subst c₀
  have hsK₀ : s ∈ K₀ := by
    rw [← hsb]
    exact mem_insert_self s {b}
  have haK : a ∈ K := by
    rw [hK, ← haw]
    exact mem_insert_self a {w}
  have hsQ : s ∈ Q := hside₁ (mem_union_right _ (by simp))
  have haP₀ : a ∈ P₀ := hside₂ (mem_union_right _ (by
    rw [← haw]
    exact mem_insert_self a {w}))
  have has : a ≠ s := fun has ↦
    disjoint_left.mp h₀'.fq haP₀ (has ▸ (by simp : s ∈ ({s, b} : Finset V)))
  have hcTailNe : c ≠ [] := by
    intro hc0
    simp [hc0] at hcL
    exact has hcL.symm
  obtain ⟨t, e, rfl⟩ := List.exists_cons_of_ne_nil hcTailNe
  have hsLast : s ∈ d.getLast? := by simp [hdL]
  have hdEq : d.dropLast ++ [s] = d := List.dropLast_append_getLast? s hsLast
  have hsDrop : s ∉ d.dropLast := by
    intro hsD
    have := hdN
    rw [← hdEq] at this
    have hdisj := (List.nodup_append.mp this).2.2
    exact List.disjoint_left.mp hdisj hsD (by simp)
  have hdcDisj : List.Disjoint d (t :: e) := by
    rw [List.disjoint_left]
    intro v hvd hvc
    have hvOld := hdStay v hvd
    have hvNew := hcStay v (by simp [hvc])
    have hsv : v ≠ s := by
      intro hvs
      subst v
      exact (List.nodup_cons.mp hcN).1 hvc
    rcases mem_insert.mp hvNew with hva | hvNew
    · subst v
      rcases mem_insert.mp hvOld with has' | hvQ₀
      · exact has has'
      · exact disjoint_left.mp h₀.nf hvQ₀ haP₀
    · rcases mem_insert.mp hvNew with hvs | hvI
      · exact hsv hvs
      · have hvP₀ := (mem_inter.mp hvI).2
        rcases mem_insert.mp hvOld with hvs | hvQ₀
        · exact disjoint_left.mp h₀.fq hvP₀ (hvs ▸ hsK₀)
        · exact disjoint_left.mp h₀.nf hvQ₀ hvP₀
  have hnewN : (d ++ t :: e).Nodup := hdN.append (List.nodup_cons.mp hcN).2 hdcDisj
  have hnewC : (d ++ t :: e).Chain' (Touch g) := by
    apply hdC.append (List.chain'_cons.mp hcC).2
    intro z hz v hv
    have hzs : s = z := by simpa [hdL] using hz
    subst z
    exact hcC.rel_head? hv
  have hnewH : (d ++ t :: e).head? = some y := by
    have hdNe : d ≠ [] := by intro hd0; simp [hd0] at hdH
    simpa [List.head?_append_of_ne_nil _ hdNe] using hdH
  have hnewL : (d ++ t :: e).getLast? = some a := by
    simpa [List.getLast?_append_cons] using hcL
  have hnewStay : ∀ v ∈ d ++ t :: e, v ∈ insert a Q := by
    intro v hv
    rcases List.mem_append.mp hv with hvd | hvc
    · rcases mem_insert.mp (hdStay v hvd) with hvs | hvQ₀
      · exact mem_insert_of_mem (hvs ▸ hsQ)
      · exact mem_insert_of_mem (hside₁ (mem_union_left _ hvQ₀))
    · rcases mem_insert.mp (hcStay v (by simp [hvc])) with hva | hvU
      · exact hva ▸ mem_insert_self a Q
      · rcases mem_insert.mp hvU with hvs | hvI
        · exact mem_insert_of_mem (hvs ▸ hsQ)
        · exact mem_insert_of_mem (mem_inter.mp hvI).1
  have hnewWitness : ∃ u ∈ d ++ t :: e, u ∈ Q ∧ Touch g w u := by
    refine ⟨u, ?_, ?_, hwu⟩
    · rcases List.mem_cons.mp huc with hus | huc
      · subst u
        exact List.mem_append_left (t :: e) (List.mem_of_mem_getLast? hsLast)
      · exact List.mem_append_right d huc
    · rcases mem_insert.mp huI with hus | huI
      · exact hus ▸ hsQ
      · exact (mem_inter.mp huI).1
  have hnewAvoid : ∀ v ∈ d ++ t :: e, v ≠ r ∧ v ≠ x := by
    intro v hv
    rcases mem_insert.mp (hnewStay v hv) with hva | hvQ
    · subst v
      exact ⟨fun har ↦ h.rk (har.symm ▸ haK),
        fun hax ↦ disjoint_left.mp h.fq hxP (hax.symm ▸ haK)⟩
    · exact ⟨fun hvr ↦ h.rn (hvr.symm ▸ hvQ),
        fun hvx ↦ disjoint_left.mp h.nf hvQ (hvx ▸ hxP)⟩
  refine ⟨a, w, d ++ t :: e, haw.trans hK.symm, hnewN, hnewC, hnewH, hnewL,
    hnewStay, hnewWitness, hnewAvoid, ?_⟩
  intro z hzG hzQ
  rcases predecessor_eq_or_predecessor hg h6 hn hl hp hmax hzG hzQ with hzp | hzPred
  · subst z
    refine ⟨s, b, hsb, d.dropLast, t, e, ?_, ?_, ?_, ?_⟩
    · calc
        d ++ t :: e = (d.dropLast ++ [s]) ++ t :: e :=
          (congrArg (fun l : List V ↦ l ++ t :: e) hdEq).symm
        _ = d.dropLast ++ s :: t :: e := by simp [List.append_assoc]
    · intro z hz
      have hzd : z ∈ d := by rw [← hdEq]; simp [hz]
      rcases mem_insert.mp (hdStay z hzd) with hzs | hzQ₀
      · exact (hsDrop (hzs ▸ hz)).elim
      · exact hzQ₀
    · have htStay := hcStay t (by simp)
      rcases mem_insert.mp htStay with hta | htU
      · exact hta.symm ▸ haP₀
      · rcases mem_insert.mp htU with hts | htI
        · exact ((List.nodup_cons.mp hcN).1 (by simp [hts])).elim
        · exact (mem_inter.mp htI).2
    · refine ⟨u₀, ?_, hbu₀⟩
      have hu₀s : u₀ ≠ s := fun hus ↦
        disjoint_left.mp h₀.nq hu₀Q (hus ▸ hsK₀)
      rw [← hdEq] at hu₀d
      rcases List.mem_append.mp hu₀d with huD | huS
      · exact huD
      · exact (hu₀s (by simpa using huS)).elim
  · obtain ⟨a₀, w₀, haw₀, d₀, t₀, e₀, hdSplit, hd₀Q, ht₀P, u₀, hu₀d, hwu₀⟩ :=
      hdPred z (mem_predecessors.mp hzPred).1 (mem_predecessors.mp hzPred).2
    refine ⟨a₀, w₀, haw₀, d₀, t₀, e₀ ++ (t :: e), ?_, hd₀Q, ht₀P, u₀, hu₀d, hwu₀⟩
    rw [hdSplit]
    simp [List.append_assoc]

theorem routedTo_all
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (m : Finset V × Finset V × Finset V)
    (hm : m ∈ orientedGates g r x y) : RoutedTo g r x y m := by
  have aux : ∀ n : ℕ, ∀ m : Finset V × Finset V × Finset V,
      m ∈ orientedGates g r x y → m.1.card = n → RoutedTo g r x y m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m hm hcard
      by_cases hne : (predecessors g r x y m).Nonempty
      · obtain ⟨p, hp, hmax⟩ := exists_max_predecessor hg h6 hn hl hne
        apply routedTo_of_max_predecessor hg h6 hn hl hm hp hmax
        have hpG := (mem_predecessors.mp hp).1
        have hpCard : p.1.card < n := by
          rw [← hcard]
          exact card_lt_card (mem_predecessors.mp hp).2
        exact ih p.1.card hpCard p hpG rfl
      · obtain ⟨h, hyQ, hxP⟩ := mem_orientedGates.mp hm
        exact h.routedTo_of_no_predecessor hg hl h6 hn hyQ hxP hne
  exact aux m.1.card m hm rfl

theorem global_gate_route
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y)
    (hsep : ∃ Q K P, GateCut g r Q K P ∧ y ∈ Q ∧ x ∈ P) :
    ∃ l : List V, l.Nodup ∧ l.Chain' (Touch g) ∧ l.head? = some y ∧
      (∀ z ∈ l, z ≠ r ∧ z ≠ x) ∧
      ∀ Q K P, GateCut g r Q K P → y ∈ Q → x ∈ P →
        ∃ a w, ({a, w} : Finset V) = K ∧
          ∃ (d : List V) (t : V) (e : List V),
            l = d ++ a :: t :: e ∧ (∀ z ∈ d, z ∈ Q) ∧ t ∈ P ∧
              ∃ u ∈ d, Touch g w u := by
  obtain ⟨Q₁, K₁, P₁, h₁, hy₁, hx₁⟩ := hsep
  have hm₁ : (Q₁, K₁, P₁) ∈ orientedGates g r x y :=
    mem_orientedGates.mpr ⟨h₁, hy₁, hx₁⟩
  have hne : (orientedGates g r x y).Nonempty := ⟨(Q₁, K₁, P₁), hm₁⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_orientedGate hg h6 hn hl hne
  rcases m with ⟨Q, K, P⟩
  simp only at hm hmax
  obtain ⟨h, hyQ, hxP⟩ := mem_orientedGates.mp hm
  change GateCut g r Q K P at h
  change y ∈ Q at hyQ
  change x ∈ P at hxP
  have hr := routedTo_all hg h6 hn hl (Q, K, P) hm
  obtain ⟨a, w, d, haw, hdN, hdC, hdH, hdL, hdStay, hwit, hdAvoid, hdPred⟩ := hr
  change ({a, w} : Finset V) = K at haw
  change ∀ v ∈ d, v ∈ insert a Q at hdStay
  change ∀ z ∈ orientedGates g r x y, z.1 ⊂ Q → _ at hdPred
  obtain ⟨u, hud, huQ, hwu⟩ := hwit
  change u ∈ Q at huQ
  have haK : a ∈ K := by
    rw [← haw]
    exact mem_insert_self a {w}
  obtain ⟨_, t, htErase, hat⟩ := h.erase_contact hg h6 hl hn hx hxP haK
  have htP : t ∈ P := mem_of_mem_erase htErase
  have htx : t ≠ x := (mem_erase.mp htErase).1
  have htd : t ∉ d := by
    intro htd
    rcases mem_insert.mp (hdStay t htd) with hta | htQ
    · exact disjoint_left.mp h.fq htP (hta ▸ haK)
    · exact disjoint_left.mp h.nf htQ htP
  have hfinalN : (d ++ [t]).Nodup := by
    apply hdN.append (by simp)
    rw [List.disjoint_left]
    intro z hzd hzt
    have hzt' : z = t := by simpa using hzt
    subst z
    exact htd hzd
  have hfinalC : (d ++ [t]).Chain' (Touch g) := by
    apply hdC.append (by simp)
    intro z hz v hv
    have haz : a = z := by simpa [hdL] using hz
    have htv : t = v := by simpa using hv
    subst z
    subst v
    exact hat
  have hfinalH : (d ++ [t]).head? = some y := by
    have hdNe : d ≠ [] := by intro hd0; simp [hd0] at hdH
    simpa [List.head?_append_of_ne_nil _ hdNe] using hdH
  have hfinalAvoid : ∀ z ∈ d ++ [t], z ≠ r ∧ z ≠ x := by
    intro z hz
    rcases List.mem_append.mp hz with hzd | hzt
    · by_cases hzy : z = y
      · subst z
        exact ⟨hy.1.symm, hxy.symm⟩
      · exact hdAvoid z hzd
    · have hzt' : z = t := by simpa using hzt
      subst z
      exact ⟨fun htr ↦ h.rf (htr.symm ▸ htP), htx⟩
  refine ⟨d ++ [t], hfinalN, hfinalC, hfinalH, hfinalAvoid, ?_⟩
  intro A L B hgate hyA hxB
  let z : Finset V × Finset V × Finset V := (A, L, B)
  have hzG : z ∈ orientedGates g r x y := mem_orientedGates.mpr ⟨hgate, hyA, hxB⟩
  have hAQ : A ⊆ Q := hmax z hzG
  by_cases heq : A = Q
  · have hzm := orientedGates_eq_of_near_eq hg h6 hn hl hzG hm heq
    have hLeq : L = K := congrArg (fun v ↦ v.2.1) hzm
    have hBeq : B = P := congrArg (fun v ↦ v.2.2) hzm
    subst A
    subst L
    subst B
    have haLast : a ∈ d.getLast? := by simp [hdL]
    have hdEq : d.dropLast ++ [a] = d := List.dropLast_append_getLast? a haLast
    have haDrop : a ∉ d.dropLast := by
      intro haD
      have hn := hdN
      rw [← hdEq] at hn
      have hdisj := (List.nodup_append.mp hn).2.2
      exact List.disjoint_left.mp hdisj haD (by simp)
    have hprefix : ∀ z ∈ d.dropLast, z ∈ Q := by
      intro z hz
      have hzd : z ∈ d := by rw [← hdEq]; simp [hz]
      rcases mem_insert.mp (hdStay z hzd) with hza | hzQ
      · exact (haDrop (hza ▸ hz)).elim
      · exact hzQ
    have huDrop : u ∈ d.dropLast := by
      have hua : u ≠ a := fun hua ↦
        disjoint_left.mp h.nq huQ (hua ▸ haK)
      rw [← hdEq] at hud
      rcases List.mem_append.mp hud with huD | huA
      · exact huD
      · exact (hua (by simpa using huA)).elim
    refine ⟨a, w, haw, d.dropLast, t, [], ?_, hprefix, htP, u, huDrop, hwu⟩
    calc
      d ++ [t] = (d.dropLast ++ [a]) ++ [t] :=
        (congrArg (fun l : List V ↦ l ++ [t]) hdEq).symm
      _ = d.dropLast ++ a :: t :: [] := by simp [List.append_assoc]
  · have hss : A ⊂ Q := Finset.ssubset_iff_subset_ne.mpr ⟨hAQ, heq⟩
    obtain ⟨a₀, w₀, haw₀, d₀, t₀, e₀, hdSplit, hd₀A, ht₀B, u₀, hu₀d, hwu₀⟩ :=
      hdPred z hzG hss
    refine ⟨a₀, w₀, haw₀, d₀, t₀, e₀ ++ [t], ?_, hd₀A, ht₀B,
      u₀, hu₀d, hwu₀⟩
    rw [hdSplit]
    simp [List.append_assoc]

end
end RailBridge.Paired
