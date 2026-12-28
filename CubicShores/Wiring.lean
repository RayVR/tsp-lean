import CubicShores.Coloring
import CubicSlots

/-!
# From a bipartite cubic graph to its two star partitions

Use the three slots at a vertex in either part as its star.
A cut gives one set of edges for each part.
-/

namespace CubicShores
open Finset RailBridge
open Hexagon (Wiring Slot)

variable {V E : Type} [DecidableEq E] {w : Wiring V E} {z : V → Bool}
    {b : Bool} {e : E} {X Y : Finset E}

def Bipartite (w : Wiring V E) (z : V → Bool) : Prop :=
  ∀ e, z (w.ends e).1 ≠ z (w.ends e).2

def pin (w : Wiring V E) (z : V → Bool) (b : Bool) (e : E) : V :=
  if z (w.ends e).1 = b then (w.ends e).1 else (w.ends e).2

def star (w : Wiring V E) (z : V → Bool) (b : Bool) (e : E) : Finset E :=
  univ.image (w.edge (pin w z b e))

omit [DecidableEq E] in
theorem Bipartite.part (hz : Bipartite w z) (b : Bool) (e : E) : z (pin w z b e) = b := by
  unfold pin
  have ha := hz e
  cases b <;> cases h₁ : z (w.ends e).1 <;> cases h₂ : z (w.ends e).2 <;>
    simp_all only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,not_true_eq_false]

omit [DecidableEq E] in
theorem Bipartite.edge (hz : Bipartite w z) (v : V) (i : Slot) :
    pin w z (z v) (w.edge v i) = v := by
  have h := w.port.apply_symm_apply (v,i)
  generalize ha : w.edge v i = a
  have ha' : (w.port.symm (v,i)).1 = a := ha
  change w.port ((w.port.symm (v,i)).1,(w.port.symm (v,i)).2) = (v,i) at h
  rw [ha'] at h
  have hv : (w.ends a).1 = v ∨ (w.ends a).2 = v := by
    cases hh : (w.port.symm (v,i)).2
    · exact Or.inl (congrArg Prod.fst (hh ▸ h : w.port (a,false) = (v,i)))
    exact Or.inr (congrArg Prod.fst (hh ▸ h : w.port (a,true) = (v,i)))
  unfold pin
  rcases hv with rfl|rfl
  · exact if_pos rfl
  exact if_neg (hz a)

theorem star_self (w : Wiring V E) (z : V → Bool) (b : Bool) (e : E) : e ∈ star w z b e := by
  unfold star pin
  split
  · exact mem_image.mpr ⟨_,mem_univ _,w.port_edge e false⟩
  exact mem_image.mpr ⟨_,mem_univ _,w.port_edge e true⟩

omit [DecidableEq E] in
theorem Bipartite.slot (hz : Bipartite w z) {v : V} (hv : z v = b) (i : Slot) :
    pin w z b (w.edge v i) = v := hv ▸ hz.edge v i

theorem Bipartite.same (hz : Bipartite w z) {a : E} (ha : a ∈ star w z b e) :
    pin w z b a = pin w z b e := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact hz.slot (hz.part b e) i

variable [Fintype E]

theorem Bipartite.stars (hz : Bipartite w z) (b : Bool) :
    Stars univ (star w z b) 3 where
  self e _ := star_self w z b e
  sub _ _ := subset_univ _
  eq _ _ _ ha := by unfold star; rw [hz.same ha]
  size e _ := by rw [star,card_image_of_injective _ (w.edge_injective _),card_univ]; rfl

def shore (w : Wiring V E) (z : V → Bool) (f : V → Bool) (b : Bool) : Finset E :=
  univ.filter fun e => f (pin w z b e) = true

omit [DecidableEq E] in
@[simp] theorem mem_shore {f : V → Bool} :
    e ∈ shore w z f b ↔ f (pin w z b e) = true := by simp [shore]

theorem Bipartite.side (hz : Bipartite w z) (f : V → Bool) (b : Bool) :
    Side univ (star w z b) (shore w z f b) := by
  refine ⟨subset_univ _,?_⟩
  intro e he a ha
  rwa [mem_shore,hz.same ha,← mem_shore]

theorem cut_iff (w : Wiring V E) (z f : V → Bool) (e : E) :
    e ∈ rim (shore w z f true) (shore w z f false) ↔ f (w.ends e).1 ≠ f (w.ends e).2 := by
  simp only [mem_rim,mem_shore,pin]
  cases z (w.ends e).1 <;> cases h₁ : f (w.ends e).1 <;> cases h₂ : f (w.ends e).2 <;> simp [h₁,h₂]

theorem cut_size (w : Wiring V E) (z f : V → Bool) :
    width (shore w z f true) (shore w z f false) = boundary w.ends f := by
  have he : rim (shore w z f true) (shore w z f false) =
      univ.filter (fun e => f (w.ends e).1 ≠ f (w.ends e).2) := by
    ext e
    simp [cut_iff]
  rw [← rim_size,he,card_filter]
  simp [boundary,jump,ne_eq,ite_not]

theorem Bipartite.recover (hz : Bipartite w z) (S : Bool → Finset E)
    (hs : ∀ b, Side univ (star w z b) (S b)) :
    ∃ f, ∀ b, shore w z f b = S b := by
  let f v := decide (w.edge v 0 ∈ S (z v))
  refine ⟨f,fun b => ?_⟩
  ext a
  rw [mem_shore]
  simp only [f,decide_eq_true_eq,hz.part]
  have h₀ : w.edge (pin w z b a) 0 ∈ star w z b a := mem_image_of_mem _ (mem_univ _)
  constructor
  · intro he
    apply (hs b).closed he
    rw [(hz.stars b).eq (mem_univ _) h₀]
    exact star_self w z b a
  exact fun he => (hs b).closed he h₀

theorem Bipartite.cubic (hz : Bipartite w z)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f) :
    Cubic univ (star w z true) (star w z false) := by
  refine ⟨hz.stars _,hz.stars _,?_⟩
  intro X Y hx hy hp
  let S := fun b : Bool => if b then X else Y
  obtain ⟨f,hf⟩ := hz.recover S (by rintro (_|_); exact hy; exact hx)
  change 3 ≤ width (S true) (S false)
  rw [← hf,← hf false,cut_size]
  apply hc
  by_contra hn
  have ha : ∀ u v, f u = f v := fun u v => Classical.byContradiction fun h => hn ⟨u,v,h⟩
  obtain ⟨v,hv⟩ : ∃ v, f v = true := by
    rcases hp.1 with ⟨a,he⟩|⟨a,he⟩
    · exact ⟨_,mem_shore.mp (show a ∈ shore w z f true by rw [hf]; exact he)⟩
    exact ⟨_,mem_shore.mp (show a ∈ shore w z f false by rw [hf]; exact he)⟩
  have hall (b : Bool) : S b = univ := by
    rw [← hf b]
    exact eq_univ_of_forall fun a => mem_shore.mpr ((ha _ v).trans hv)
  exact hp.2.elim (fun h => h (hall true)) (fun h => h (hall false))

end CubicShores
