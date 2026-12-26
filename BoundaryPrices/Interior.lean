import BoundaryPrices.Conflicts

/-!
# Connectivity inside a six-edge shore

A visible partial row has only one possible obstruction. A cut through this obstruction supplies all the candidate repair edges.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S X Y : Finset V} {T U : Finset E}
    {u : V} {z : Row E} {b : Bool} {A Z : Finset E} {o : E}

/-- Each repaired color connects the whole shore without help from the exterior. -/
def Interior (g : E → V × V) (S : Finset V) (z : Row E) : Prop :=
  ∀ t, Joins g (z.edges t) S

/-- In a visible row each failure of connectivity has a nonempty trace. -/
theorem Visible.joins (hv : Visible g u S Z A) (hu : u ∉ S)
    (h : ∀ T, Trace g u S Z A o T → T = ∅) : Joins g Z S := by
  intro v hv' w hw f hf
  let l (i : V) := f i ^^ f (port g S o)
  let T := A.filter fun e => l (port g S e)
  have hi : Flat g u S Z l := by
    intro e hz ha hb _ _
    simp only [l,hf e (mem_inter.mpr ⟨hz,mem_inside.mpr ⟨ha,hb⟩⟩)]
  have hT : o ∉ T := by simp [T,l]
  have hzero := h T ⟨filter_subset _ _,hT,l,hi,fun e he => by simp [T,he]⟩
  have hz (e) (he : e ∈ A) : l (port g S e) = false := by
    have : e ∉ T := by simp [hzero]
    simpa [T,he] using this
  have hall (i) (hmem : i ∈ S) : l i = false :=
    hv l hi hz i hmem (fun h => hu (h ▸ hmem))
  simpa [l] using (hall v hv').trans (hall w hw).symm

variable [Fintype V]

private theorem pair_of_failure (hu : u ∉ S) (hd : CleanSix g u S z) (hl : Local g u S z)
    (ha : color z.x b ∩ border g S = A) (h4 : A.card ≤ 4) (ho : o ∈ A)
    (hn : ¬ Joins g (z.edges b) S) :
    ∃ k : ↥((A.erase o).powersetCard 2), Trace g u S (z.edges b) A o k.val := by
  have hv := hl.2 b
  rw [active_of_clean hd.2.2 hd.2.1,ha] at hv
  by_contra h
  apply hn
  apply hv.joins (o := o) hu
  intro R ht
  by_contra hne
  have he := ht.even_own hu (hl.1 b) subset_union_left (by rw [ha])
  rw [ha,inter_eq_left.mpr ht.1] at he
  exact h ⟨⟨R,mem_powersetCard.mpr ⟨ht.erase_subset,ht.pair ho h4 he hne⟩⟩,ht⟩

theorem Local.split (hu : u ∉ S) (hd : CleanSix g u S z) (hl : Local g u S z)
    (ha : color z.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hn : ¬ Interior g S z) :
    ∃ k : ↥((A.erase o).powersetCard 2), Trace g u S (z.edges b) A o k.val := by
  by_cases hj : Joins g (z.edges b) S
  · have hv : ¬ Joins g (z.edges (!b)) S := by
      intro h
      apply hn
      intro t
      rcases (show ∀ a b : Bool, a = b ∨ a = !b by decide) t b with rfl|rfl
      · exact hj
      exact h
    have hs := color_count g S z.x b
    rw [ha,h4,hd.1] at hs
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (color z.x (!b) ∩ border g S).card by omega)
    obtain ⟨k,_⟩ := pair_of_failure hu hd hl rfl (by omega) hp hv
    obtain ⟨hk,he⟩ := mem_powersetCard.mp k.property
    have hh := card_le_card hk
    rw [card_erase_of_mem hp] at hh
    omega
  exact pair_of_failure hu hd hl ha h4.le ho hj

#print axioms Visible.joins
#print axioms Local.split

omit [Fintype V] in
theorem CleanSix.more (hd : CleanSix g u S z) {e : E} (hi : e ∈ inside g S) :
    CleanSix g u S (z.addEdges {e}) := by
  have hne : e ∉ border g S := fun h =>
    mem_border.mp h (iff_of_true (mem_inside.mp hi).1 (mem_inside.mp hi).2)
  exact ⟨hd.1,disjoint_union_left.mpr ⟨hd.2.1,by simpa using hne⟩,hd.2.2⟩

private theorem full_trace (hu : u ∉ S) (hd : CleanSix g u S z) (hl : Local g u S z)
    (ha : color z.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hn : ¬ Interior g S z) (hZ : Z ⊆ inside g S)
    (he : ∀ e ∈ Z, ¬ Interior g S (z.addEdges {e})) :
    ∃ k : ↥((A.erase o).powersetCard 2), Trace g u S ((z.addEdges Z).edges b) A o k.val := by
  obtain ⟨k,hk⟩ := hl.split hu hd ha h4 ho hn
  have hv := hl.2 b
  rw [active_of_clean hd.2.2 hd.2.1,ha] at hv
  refine ⟨k,trace_all hv hk ?_⟩
  intro e he'
  obtain ⟨t,ht⟩ := (hl.addEdges {e}).split hu (hd.more (hZ he')) ha h4 ho (he e he')
  have hs : Same g S z z := fun _ _ => ⟨rfl,Iff.rfl⟩
  have hh := split_unique (f := fun _ : Unit => z) hu ha h4 ho
    (fun _ => ⟨hl,hs⟩) () k t hk (trace_sub ht)
  subst t
  exact ht

/-- If the interior is incomplete, one cut gives a set of sufficient repairs.
Each exit from that cut connects both colors inside the shore. -/
theorem Local.exits (hu : u ∉ S) (hd : CleanSix g u S z) (hl : Local g u S z)
    (ht : Triples g S T U) {i : E} (hi : i ∈ T ∪ U)
    (ha : color z.x b ∩ border g S = major T U i)
    (hn : ¬ Interior g S z) :
    ∃ X, Separates g S T U i X ∧ ∀ e ∈ across g S X, Interior g S (z.addEdges {e}) := by
  classical
  let Z := (inside g S).filter fun e => ¬ Interior g S (z.addEdges {e})
  have h4 := major_card ht.left ht.right ht.disjoint i
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < (major T U i).card by omega)
  obtain ⟨k,hsub,_,f,hf,hval⟩ := full_trace hu hd hl ha h4 ho hn
    (filter_subset _ _ : Z ⊆ inside g S) (fun _ he => (mem_filter.mp he).2)
  let X := S.filter fun v => f v
  have hx : X ⊆ S := filter_subset _ _
  have heq : major T U i ∩ border g X = k.val := by
    ext e
    by_cases he : e ∈ major T U i
    · have hb := major_subset hi he
      rw [ht.total] at hb
      have hp := (port_side hb (Subset.refl S)).mpr hb
      rw [mem_inter,hval e he,← port_side hb hx]
      simp [X,hp,he]
    exact iff_of_false (fun h => he (mem_inter.mp h).1) (fun h => he (hsub h))
  refine ⟨X,⟨hx,?_⟩,?_⟩
  · rw [heq]
    exact (mem_powersetCard.mp k.property).2
  intro e he
  obtain ⟨hl,hr,hne⟩ := mem_across.mp he
  by_contra hbad
  have hz : e ∈ Z := mem_filter.mpr ⟨mem_inside.mpr ⟨hl,hr⟩,hbad⟩
  have hw := hf e (by rw [Row.more]; exact mem_union_right _ hz) hl hr
    (fun h => hu (h ▸ hl)) (fun h => hu (h ▸ hr))
  exact hne (by simp [X,hl,hr,hw])

#print axioms Local.exits

/-- One interior works for all compatible exterior actions with an active
edge of each color. The exterior does not need to be connected. -/
theorem Interior.valid {y : Row E} (hu : u ∉ S) (hi : Interior g S z)
    (hl : Local g u S z) (hs : Same g S z y) (hr : Local g u Sᶜ y)
    (hp : ∀ b, (active g u S (y.edges b)).Nonempty) :
    Valid g u (glue g S z y) := by
  choose p hp' using hp
  apply (local_iff_fits hl hs hr (fun _ => rfl) hp').mpr
  intro b R ht _
  obtain ⟨hR,ho,f,hf,hval⟩ := ht
  have hmem (e) (he : e ∈ active g u S (y.edges b)) : port g S e ∈ S := by
    have hb := (mem_active.mp he).1.2
    exact (port_side hb (Subset.refl S)).mpr hb
  apply eq_empty_iff_forall_not_mem.mpr
  intro e he
  have heq := hi b _ (hmem (p b) (hp' b)) _ (hmem e (hR he)) f fun k hk => by
    obtain ⟨hz,hi⟩ := mem_inter.mp hk
    obtain ⟨ha,hb⟩ := mem_inside.mp hi
    exact hf k hz ha hb (fun h => hu (h ▸ ha)) (fun h => hu (h ▸ hb))
  exact ho ((hval _ (hp' b)).mpr (heq.trans ((hval _ (hR he)).mp he)))

#print axioms Interior.valid

end
end RailBridge.ShorePrice
