import MarkedProfiles

/-!
# Contraction at a four-edge cut

Each contraction keeps all edge indices. Edges in the other shore become loops at the root. The star of each original vertex stays the same.
-/

namespace RailBridge.Paired
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E]

def sideVertex (S : Finset V) (u : V) : Option ↥S :=
  if h : u ∈ S then some ⟨u,h⟩ else none

def sideGraph (g : E → V × V) (S : Finset V) (e : E) : Option ↥S × Option ↥S :=
  (sideVertex S (g e).1, sideVertex S (g e).2)

omit [Fintype E] in
theorem side_some (S : Finset V) (v : S) : sideVertex S v.val = some v := by
  simp [sideVertex, v.property]

omit [Fintype E] in
theorem side_none (S : Finset V) {u : V} (hu : u ∉ S) : sideVertex S u = none :=
  dif_neg hu

theorem side_star (g : E → V × V) (S : Finset V) (v : S) :
    star (sideGraph g S) (some v) = star g v.val := by
  have hs (u) : sideVertex S u = some v ↔ u = v.val := by
    unfold sideVertex
    split
    · simp [Subtype.ext_iff]
    · next h =>
        have hn : u ≠ v.val := fun he => h (he.symm ▸ v.property)
        simp [hn]
  ext e
  simp [star, sideGraph, hs]

theorem root_star (g : E → V × V) (S : Finset V) :
    star (sideGraph g S) none =
      univ.filter (fun e => decide ((g e).1 ∈ S) ≠ decide ((g e).2 ∈ S)) := by
  ext e
  by_cases h : (g e).1 ∈ S <;> by_cases k : (g e).2 ∈ S <;>
    simp [star, sideGraph, sideVertex, h, k]

theorem root_size (g : E → V × V) (S : Finset V) :
    (star (sideGraph g S) none).card = boundary g (fun v => decide (v ∈ S)) := by
  rw [root_star, card_filter, boundary]
  refine sum_congr rfl fun e _ => ?_
  simp [jump]

variable [Fintype V]

theorem other_root (g : E → V × V) (S : Finset V) :
    star (sideGraph g Sᶜ) none = star (sideGraph g S) none := by
  rw [root_star, root_star]
  ext e
  simp

theorem side_quartic {g : E → V × V} (hg : Quartic g) {S : Finset V}
    (ho : S ≠ univ) (h : (star (sideGraph g S) none).card = 4) : Quartic (sideGraph g S) := by
  refine ⟨?_, ?_⟩
  · rintro (_|v)
    · exact h
    · rw [side_star, hg.degree]
  · have hs : Function.Surjective (sideVertex S) := by
      rintro (_|v)
      · obtain ⟨u,hu⟩ := not_forall.mp (mt eq_univ_of_forall ho)
        exact ⟨u,side_none S hu⟩
      · exact ⟨_,side_some S v⟩
    rintro z ⟨u,v,hz⟩
    obtain ⟨i,rfl⟩ := hs u
    obtain ⟨j,rfl⟩ := hs v
    exact hg.cuts (z ∘ sideVertex S) ⟨i,j,hz⟩

#print axioms side_quartic

end RailBridge.Paired

/-!
# Add the rank bounds across a four-edge cut

The interior test omits all edges at the artificial vertex.
The exterior test uses the full contracted graph.
-/

namespace RailBridge.Paired
open Finset

variable {V E W : Type}

/-- Delete the root. Replace edges at the root by loops, which have zero rank. -/
def interior (a : E → Option V × Option V) (r : V) (e : E) : V × V :=
  match a e with
  | (some u, some v) => (u,v)
  | _ => (r,r)

variable [DecidableEq V]

def paint (g : E → V × V) (S : Finset V) (X Y : W → E → Bool) (i : W) (e : E) : Bool :=
  if (g e).1 ∈ S ∧ (g e).2 ∈ S then X i e else Y i e

variable [Fintype V] [Fintype E] [Fintype W]
    {g : E → V × V} {S : Finset V} {p : W → ℝ} {X Y : W → E → Bool}

theorem paint_rank (r : S)
    (hx : ColorRank (interior (sideGraph g S) r) p X)
    (hy : ColorRank (sideGraph g Sᶜ) p Y) :
    ColorRank g p (paint g S X Y) := by
  let l : Option ↥(Sᶜ) → V := Option.elim' r.val Subtype.val
  have hcover (v : V) : (∃ u : S, u.val = v) ∨ ∃ w, l w = v := by
    by_cases h : v ∈ S
    · exact .inl ⟨⟨v,h⟩,rfl⟩
    · exact .inr ⟨some ⟨v,mem_compl.mpr h⟩,rfl⟩
  unfold ColorRank at *
  intro α _ h f hc hl
  refine RankBound.splice Subtype.val l hcover ⟨r,none,rfl⟩ hx hy ?_ ?_ h f hc hl
  · intro i z hz e he
    by_cases ha : (g e).1 ∈ S <;> by_cases hb : (g e).2 ∈ S <;>
      simp only [interior, sideGraph, sideVertex, ha, hb, ↓reduceDIte]
    apply hz e
    simpa [color,paint,ha,hb] using he
  · intro i z hz hs e he
    have collapse (u : V) : z (l (sideVertex Sᶜ u)) = z u := by
      by_cases hu : u ∈ S
      · rw [side_none _ (by simpa using hu)]
        exact hs r ⟨u,hu⟩
      · simp [sideVertex, hu, l]
    simp only [sideGraph, collapse]
    by_cases hall : (g e).1 ∈ S ∧ (g e).2 ∈ S
    · exact hs ⟨_,hall.1⟩ ⟨_,hall.2⟩
    · exact hz e (by simpa [color,paint,hall] using he)

omit [Fintype V] [Fintype W] in
theorem paint_left (ha : ∀ i, ∀ e ∈ star (sideGraph g S) none, X i e = Y i e)
    (i : W) (v : S) (e : E) (he : e ∈ star g v.val) : paint g S X Y i e = X i e := by
  unfold paint
  split
  · rfl
  next hn =>
    apply (ha i e ?_).symm
    rw [root_star, mem_filter]
    have hv := v.property
    have hh := (mem_filter.mp he).2
    refine ⟨mem_univ _, ?_⟩
    by_cases hu : (g e).1 ∈ S <;> by_cases hw : (g e).2 ∈ S
    · exact (hn ⟨hu,hw⟩).elim
    · simp [hu,hw]
    · simp [hu,hw]
    · have h₁ : (g e).1 ≠ v.val := fun h => hu (h.symm ▸ hv)
      have h₂ : (g e).2 ≠ v.val := fun h => hw (h.symm ▸ hv)
      simp [h₁,h₂] at hh

omit [Fintype W] in
theorem paint_right (i : W) (v : ↥(Sᶜ)) (e : E) (he : e ∈ star g v.val) :
    paint g S X Y i e = Y i e := by
  apply if_neg
  rintro ⟨hu,hw⟩
  have hv := mem_compl.mp v.property
  have h₁ : (g e).1 ≠ v.val := fun h => hv (h ▸ hu)
  have h₂ : (g e).2 ≠ v.val := fun h => hv (h ▸ hw)
  simp [star,h₁,h₂] at he

#print axioms paint_rank

end RailBridge.Paired

/-!
# Marked distributions across a four-edge cut

There is one test on the open shore for each omitted state.
The other side needs only the ordinary marked distribution.
The cut can have four distinct ends on each side.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- At the root, test the four laws that omit one state.
Only the edges away from the root enter the rank bound. -/
def Responds (g : E → Option V × Option V) : Prop :=
  ∀ A B : V → E, (∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v) →
    ∀ e, Ports g e → ∃ r : V, ∀ s, Profile g (interior g r) A B e (omitState s)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem number_star (S : Finset E) (h : S.card = 4) :
    ∃ e : Fin 4 → E, Function.Injective e ∧ univ.image e = S := by
  let u := Fintype.equivOfCardEq (show Fintype.card (Fin 4) = Fintype.card ↥S by
    rw [Fintype.card_fin, Fintype.card_coe, h])
  refine ⟨fun i => (u i).val, Subtype.val_injective.comp u.injective, ?_⟩
  ext d
  constructor
  · rintro hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact (u i).property
  · intro hd
    exact mem_image.mpr ⟨u.symm ⟨d,hd⟩, mem_univ _, by simp⟩

variable {g : E → V × V} {A B : V → E} {S : Finset V}

omit [Fintype V] [DecidableEq E] in
private theorem at_vertex {W U : Type} [Fintype W] [Fintype U] {a : E → U × U}
    {p : W → ℝ} {X Z : W → E → Bool}
    (h : OnShore (sideGraph g S) a (A ∘ Subtype.val) (B ∘ Subtype.val) p X)
    (v : S) (ha : A v.val ∈ star g v.val) (hb : B v.val ∈ star g v.val)
    (hz : ∀ i, ∀ d ∈ star g v.val, Z i d = X i d) :
    (∀ i, Even (∑ d ∈ star g v.val, (Z i d).toNat)) ∧
    sep p Z (A v.val) (B v.val) = 2/3 ∧
    ∀ d ∈ star g v.val, ∀ f ∈ star g v.val, sep p Z d f ≤ 2/3 := by
  have he (d) (hd : d ∈ star g v.val) (f) (hf : f ∈ star g v.val) :
      sep p Z d f = sep p X d f := by simp only [sep, rate, fun i => hz i d hd, fun i => hz i f hf]
  refine ⟨?_, (he _ ha _ hb).trans (h.marked v), ?_⟩
  · intro i
    have hx := h.even i (some v)
    rw [side_star] at hx
    rw [sum_congr rfl (fun d hd => congrArg Bool.toNat (hz i d hd))]
    exact hx
  · intro d hd f hf
    rw [he _ hd _ hf]
    have hx := h.bound v
    rw [side_star] at hx
    exact hx _ hd _ hf

/-- Replace one vertex of a marked graph by a shore with the four responses. -/
theorem marked_splice (hq : Quartic (sideGraph g S))
    (hs : Responds (sideGraph g S)) (ho : Marked (sideGraph g Sᶜ)) : Marked g := by
  intro A B hab
  have ht (T : Finset V) (v : T) :
      A v.val ∈ star (sideGraph g T) (some v) ∧ B v.val ∈ star (sideGraph g T) (some v) ∧
        A v.val ≠ B v.val := by rw [side_star]; exact hab _
  obtain ⟨e,he⟩ := number_star _ (hq.degree none)
  have hf : Ports (sideGraph g Sᶜ) e := ⟨he.1, he.2.trans (other_root g S).symm⟩
  obtain ⟨m,hout,h1,hcap⟩ := ho.cap (A := A ∘ Subtype.val) (B := B ∘ Subtype.val) hf (ht Sᶜ)
  obtain ⟨r,h⟩ := hs (A ∘ Subtype.val) (B ∘ Subtype.val) (ht S) e he
  obtain ⟨W,_,p,X,Y,hp,hp1,hx,hy,ha⟩ := Profile.align hq he hf (fill_profile h h1 hcap) hout
  let Z := paint g S X Y
  have hall (v : V) : (∀ i, Even (∑ d ∈ star g v, (Z i d).toNat)) ∧
      sep p Z (A v) (B v) = 2/3 ∧
      ∀ d ∈ star g v, ∀ f ∈ star g v, sep p Z d f ≤ 2/3 := by
    by_cases hv : v ∈ S
    · exact at_vertex hx ⟨v,hv⟩ (hab v).1 (hab v).2.1 (fun i => paint_left ha i ⟨v,hv⟩)
    · exact at_vertex hy ⟨v,mem_compl.mpr hv⟩ (hab v).1 (hab v).2.1
        (fun i => paint_right (X := X) (Y := Y) i ⟨v,mem_compl.mpr hv⟩)
  exact ⟨W,inferInstance,p,Z,hp,hp1,fun i v => (hall v).1 i,
    paint_rank r hx.rank hy.rank,fun v => (hall v).2.1,fun v => (hall v).2.2⟩

#print axioms marked_splice

end RailBridge.Paired

/-!
# Loops from the contraction

These loops belong to no star. The open shore can discard them before the test.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {g : E → Option V × Option V}

theorem response_drop
    (h : Responds (fun d : {e : E // (g e).1 ≠ (g e).2} => g d.val)) : Responds g := by
  intro A B hab e he
  let D := {d : E // (g d).1 ≠ (g d).2}
  let H := fun d : D => g d.val
  let a : V → D := fun v => ⟨A v,nonloop_of_mem_star (hab v).1⟩
  let b : V → D := fun v => ⟨B v,nonloop_of_mem_star (hab v).2.1⟩
  have hmem (i) : e i ∈ star g none := by
    rw [← he.2]; exact mem_image_of_mem _ (mem_univ i)
  let f : Fin 4 → D := fun i => ⟨e i,nonloop_of_mem_star (hmem i)⟩
  have hstar (v) (d : D) : d ∈ star H v ↔ d.val ∈ star g v := by simp [star,H]
  have hf : Ports H f := by
    refine ⟨fun i j hij => he.1 (congrArg Subtype.val hij), ?_⟩
    ext d
    rw [hstar,← he.2,mem_image,mem_image]
    exact ⟨fun ⟨i,hi,hid⟩ => ⟨i,hi,congrArg Subtype.val hid⟩,
      fun ⟨i,hi,hid⟩ => ⟨i,hi,Subtype.ext hid⟩⟩
  obtain ⟨r,hr⟩ := h a b (fun v => ⟨(hstar _ _).mpr (hab v).1,(hstar _ _).mpr (hab v).2.1,
    fun h => (hab v).2.2 (congrArg Subtype.val h)⟩) f hf
  refine ⟨r,fun s => ?_⟩
  obtain ⟨I,_,p,x,hp,h1,hx,hrank,hm,hd,hs⟩ := hr s
  refine ⟨I,inferInstance,p,fun i => extendEdges g (x i),hp,h1,fun i => parity_ext (hx i),
    ?_,fun v => (sep_ext p x (a v) (b v)).trans (hm v),?_,?_⟩
  · intro α _ l z hz hl
    refine hrank l z ?_ hl
    intro i d hd
    apply hz i d.val
    simpa [color, extendEdges, d.2] using hd
  · intro v d hu k hv
    let u : D := ⟨d,nonloop_of_mem_star hu⟩
    let w : D := ⟨k,nonloop_of_mem_star hv⟩
    rw [sep_ext p x u w]
    exact hd v u ((hstar _ _).mpr hu) w ((hstar _ _).mpr hv)
  · have eq (i) : extendEdges g (x i) ∘ e = x i ∘ f := by
      funext j
      simp [extendEdges,nonloop_of_mem_star (hmem j),f]
    intro k
    simp only [eq,hs]

#print axioms response_drop

end RailBridge.Paired
