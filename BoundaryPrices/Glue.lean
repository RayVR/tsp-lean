import BoundaryPrices.Choices

/-!
# Join a local response to an arbitrary exterior
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {S : Finset V}

/-- One coloring and its shared repair. -/
structure Row (E : Type) where
  x : E → Bool
  H : Finset E

variable {r s d t : Row E}

def Row.edges (r : Row E) (b : Bool) := color r.x b ∪ r.H

/-- Both sides must agree on the crossing edges. -/
def Same (g : E → V × V) (S : Finset V) (r s : Row E) : Prop :=
  ∀ e ∈ border g S, r.x e = s.x e ∧ (e ∈ r.H ↔ e ∈ s.H)

def glue (g : E → V × V) (S : Finset V) (r s : Row E) : Row E :=
  ⟨fun e => if e ∈ inside g S then r.x e else s.x e,
    (r.H ∩ inside g S) ∪ (s.H \ inside g S)⟩

def Valid (g : E → V × V) (u : V) (r : Row E) : Prop :=
  Parity g r.x ∧ ∀ b, Away g u (r.edges b)

/-- The conditions use only the shore and its boundary. -/
def Local (g : E → V × V) (u : V) (S : Finset V) (r : Row E) : Prop :=
  (∀ b U, U ⊆ S → Even (color r.x b ∩ border g U).card) ∧
  ∀ b, Visible g u S (r.edges b) (active g u S (r.edges b))

/-- The exterior pays for the crossing repair edges. -/
def bill (g : E → V × V) (S : Finset V) (w : E → ℝ)
    (C : V → (E → Bool) → ℝ) (r : Row E) :=
  6 * (∑ e ∈ r.H ∩ inside g S, w e) + ∑ v ∈ S, C v r.x

def price [Fintype V] (w : E → ℝ) (C : V → (E → Bool) → ℝ) (r : Row E) :=
  6 * (∑ e ∈ r.H, w e) + ∑ v, C v r.x

omit [DecidableEq E] in
theorem Same.symm (h : Same g S r s) : Same g S s r :=
  fun e he => ⟨(h e he).1.symm,(h e he).2.symm⟩

omit [DecidableEq E] in
theorem Same.trans (h : Same g S r s) (h' : Same g S s t) : Same g S r t :=
  fun e he => ⟨(h e he).1.trans (h' e he).1,(h e he).2.trans (h' e he).2⟩

theorem Same.own (h : Same g S r s) (b : Bool) :
    color r.x b ∩ border g S = color s.x b ∩ border g S := by
  ext e
  by_cases he : e ∈ border g S
  · simp only [mem_inter,color,mem_filter,(h e he).1]
  · simp only [mem_inter,he,and_false]

theorem Same.active (h : Same g S r s) (b : Bool) :
    active g u S (r.edges b) = active g u S (s.edges b) := by
  ext e
  by_cases he : e ∈ border g S
  · simp only [mem_active,Row.edges,mem_union,color,mem_filter,(h e he).1,(h e he).2]
  · simp only [mem_active,he,and_false,false_and]

theorem glue_same : Same g S (glue g S r s) s := by
  intro e he
  have hi : e ∉ inside g S := fun h =>
    mem_border.mp he (iff_of_true (mem_inside.mp h).1 (mem_inside.mp h).2)
  simp only [glue,hi,if_false,mem_union,mem_inter,mem_sdiff]
  simp

theorem glue_inside (b : Bool) (e) (he : e ∈ inside g S) :
    e ∈ (glue g S r s).edges b ↔ e ∈ r.edges b := by
  simp only [Row.edges,glue,color,mem_union,mem_filter,mem_inter,mem_sdiff,he,if_true]
  simp

theorem glue_outside [Fintype V] (b : Bool) (e) (he : e ∈ inside g Sᶜ) :
    e ∈ (glue g S r s).edges b ↔ e ∈ s.edges b := by
  have hn : e ∉ inside g S := fun h =>
    mem_compl.mp (mem_inside.mp he).1 (mem_inside.mp h).1
  simp only [Row.edges,glue,color,mem_union,mem_filter,mem_inter,mem_sdiff,hn,if_false]
  simp

theorem Same.star_left (h : Same g S r s) {v} (hv : v ∈ S) (e) (he : e ∈ star g v) :
    (glue g S r s).x e = r.x e := by
  by_cases hi : e ∈ inside g S
  · exact if_pos hi
  have hb : e ∈ border g S := by
    apply mem_border.mpr
    intro h'
    apply hi
    by_cases ha : (g e).1 = v
    · have a := ha.symm ▸ hv
      exact mem_inside.mpr ⟨a,h'.mp a⟩
    · have b : (g e).2 = v := by simpa [Paired.star,ha] using he
      exact mem_inside.mpr ⟨h'.mpr (b.symm ▸ hv),b.symm ▸ hv⟩
  exact (if_neg hi).trans (h e hb).1.symm

theorem star_right {v} (hv : v ∉ S) (e) (he : e ∈ star g v) :
    (glue g S r s).x e = s.x e := by
  apply if_neg
  intro hi
  obtain ⟨ha,hb⟩ := mem_inside.mp hi
  have ha' : (g e).1 ≠ v := fun h => hv (h ▸ ha)
  have hb' : (g e).2 ≠ v := fun h => hv (h ▸ hb)
  simp [Paired.star,ha',hb'] at he

theorem Local.star_even (h : Local g u S r) {v} (hmem : v ∈ S) :
    Even (∑ e ∈ star g v, (r.x e).toNat) := by
  have he := h.1 true {v} (singleton_subset_iff.mpr hmem)
  have hb : border g {v} = star g v := by
    ext e
    simp [Paired.star,ne_eq]
  have hc : color r.x true ∩ star g v = (star g v).filter fun e => r.x e := by
    ext e
    simp [color,and_comm]
  rw [hb,hc,card_eq_sum_ones,sum_filter] at he
  have heq (e : E) : (if r.x e then 1 else 0 : ℕ) = (r.x e).toNat := by
    cases r.x e <;> rfl
  simpa only [heq] using he

theorem Local.parity (h : Local g u S r) (hs : Same g S r s)
    (hv : ∀ v ∉ S, Even (∑ e ∈ star g v, (s.x e).toNat)) :
    Parity g (glue g S r s).x := by
  intro v
  by_cases hmem : v ∈ S
  · rw [sum_congr rfl (fun e he => congrArg Bool.toNat (hs.star_left hmem e he))]
    exact h.star_even hmem
  · rw [sum_congr rfl (fun e he =>
      congrArg Bool.toNat (star_right (r := r) (s := s) hmem e he))]
    exact hv v hmem

variable [Fintype V] {A : Bool → Finset E} {p : Bool → E}

theorem valid_iff_fits (hl : Local g u S r) (hs : Same g S r s)
    (hv : ∀ v ∉ S, Even (∑ e ∈ star g v, (s.x e).toNat))
    (ho : ∀ b, Visible g u Sᶜ (s.edges b) (A b))
    (ha : ∀ b, active g u S (s.edges b) = A b) (hp : ∀ b, p b ∈ A b) :
    Valid g u (glue g S r s) ↔ ∀ b, Fits g u S (r.edges b) (s.edges b) (A b) (p b) := by
  refine (and_iff_right (hl.parity hs hv)).trans ?_
  apply forall_congr'
  intro b
  have hi := hl.2 b
  rw [hs.active,ha] at hi
  exact away_iff_trace (glue_inside b) (glue_outside b)
    ((glue_same.active b).trans (ha b)) (hp b) hi (ho b)

/-- Both menus can consist entirely of local actions. -/
theorem local_iff_fits (hl : Local g u S r) (hs : Same g S r s) (hr : Local g u Sᶜ s)
    (ha : ∀ b, active g u S (s.edges b) = A b) (hp : ∀ b, p b ∈ A b) :
    Valid g u (glue g S r s) ↔ ∀ b, Fits g u S (r.edges b) (s.edges b) (A b) (p b) := by
  apply valid_iff_fits hl hs (fun _ h => hr.star_even (mem_compl.mpr h)) _ ha hp
  intro b
  rw [← ha,← active_compl]
  exact hr.2 b

/-- The fixed exterior adds the same amount to every interior bill. -/
theorem price_glue (hs : Same g S r s) (w : E → ℝ) (C : V → (E → Bool) → ℝ)
    (hc : ∀ v, StarPrice (star g v) (C v)) :
    price w C (glue g S r s) = bill g S w C r +
      (6 * (∑ e ∈ s.H \ inside g S, w e) + ∑ v ∈ Sᶜ, C v s.x) := by
  have hd : Disjoint (r.H ∩ inside g S) (s.H \ inside g S) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have hr : ∑ v ∈ S, C v (glue g S r s).x = ∑ v ∈ S, C v r.x :=
    sum_congr rfl fun v hv => (hc v).congr (hs.star_left hv)
  have ht : ∑ v ∈ Sᶜ, C v (glue g S r s).x = ∑ v ∈ Sᶜ, C v s.x :=
    sum_congr rfl fun v hv => (hc v).congr (star_right (mem_compl.mp hv))
  unfold price bill
  rw [← sum_add_sum_compl S (fun v => C v (glue g S r s).x),hr,ht]
  change 6 * (∑ e ∈ (r.H ∩ inside g S) ∪ (s.H \ inside g S), w e) + _ = _
  rw [sum_union hd]
  ring

#print axioms valid_iff_fits
#print axioms price_glue

omit [Fintype V] in
@[simp] theorem glue_absorb : glue g S r (glue g S t s) = glue g S r s := by
  unfold glue
  congr 1
  · funext e
    by_cases h : e ∈ inside g S <;> simp [h]
  · ext e
    by_cases h : e ∈ inside g S <;> simp [h]

omit [Fintype V] in
@[simp] theorem glue_self : glue g S r r = r := by
  obtain ⟨x,H⟩ := r
  simp only [glue,ite_self,Row.mk.injEq,true_and]
  ext e
  by_cases h : e ∈ inside g S <;> simp [h]

theorem Valid.local_of_active (h : Valid g u r) (hg : Quartic g)
    (hp : ∀ b, p b ∈ active g u S (r.edges b)) : Local g u S r :=
  ⟨fun b U _ => even_inter_border (even_color h.1 hg b) U,
    fun b => visible_of_away (h.2 b) (hp b)⟩

/-- Every completion has a substitute with the same exterior, at no extra cost. -/
def Represents (g : E → V × V) (u : V) (S : Finset V) (d : Row E)
    (w : E → ℝ) (C : V → (E → Bool) → ℝ) (R : Finset (Row E))
    (K : Row E → Finset (Row E)) : Prop :=
  ∀ s, Same g S s d → ∀ r ∈ R, Valid g u (glue g S r s) →
    ∃ j ∈ K (glue g S r s), Valid g u (glue g S j s) ∧ price w C (glue g S j s) ≤ price w C (glue g S r s)

variable {w : E → ℝ} {C : V → (E → Bool) → ℝ} {R : Finset (Row E)} {K : Row E → Finset (Row E)}

theorem represents_of_fits
    (hc : ∀ v, StarPrice (star g v) (C v))
    (hl : ∀ r ∈ R, Local g u S r ∧ Same g S r d)
    (ha : ∀ b, active g u S (d.edges b) = A b) (hp : ∀ b, p b ∈ A b)
    (hk : ∀ s, K s ⊆ R)
    (h : ∀ s, Same g S s d → Valid g u s → ∀ r ∈ R,
      (∀ b, Fits g u S (r.edges b) (s.edges b) (A b) (p b)) →
      ∃ j ∈ K s, (∀ b, Fits g u S (j.edges b) (s.edges b) (A b) (p b)) ∧
        bill g S w C j ≤ bill g S w C r) :
    Represents g u S d w C R K := by
  intro s hs r hr hv
  have hd : Same g S (glue g S r s) d := glue_same.trans hs
  have hf (j) (hj : j ∈ R) :
      Valid g u (glue g S j s) ↔
        ∀ b, Fits g u S (j.edges b) ((glue g S r s).edges b) (A b) (p b) := by
    have ho (b : Bool) : Visible g u Sᶜ ((glue g S r s).edges b) (A b) := by
      rw [← ha b,← hd.active b,← active_compl]
      apply visible_of_away (hv.2 b) (p := p b)
      rw [active_compl,hd.active b,ha]
      exact hp b
    rw [← valid_iff_fits (hl j hj).1 ((hl j hj).2.trans hd.symm)
      (fun v _ => hv.1 v) ho (fun b => (hd.active b).trans (ha b)) hp,glue_absorb]
  obtain ⟨j,hj,hfit,hbill⟩ := h _ hd hv _ hr ((hf r hr).mp hv)
  refine ⟨j,hj,(hf j (hk _ hj)).mpr hfit,?_⟩
  rw [price_glue ((hl j (hk _ hj)).2.trans hs.symm) w C hc,
    price_glue ((hl r hr).2.trans hs.symm) w C hc]
  exact add_le_add_right hbill _

#print axioms represents_of_fits

end
end RailBridge.ShorePrice
