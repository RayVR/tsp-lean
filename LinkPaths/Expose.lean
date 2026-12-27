import LinkPaths.Double
import LinkPaths.GroupTours
import LinkPaths.ShoreTriples

/-!
# Choice of the labels on one group

A permutation of the labels can reverse the two bits in an order.
Both bits already satisfy the same requirements. Each piece can
therefore accept any distinct labels on one group.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V E J : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {D A B P : Finset E} {c z : E → Fin 3} {G : J → Finset E}

omit [Fintype E] [DecidableEq E] in
private theorem agree (hc : Set.InjOn c P) (hz : Set.InjOn z P) :
    ∃ p : Equiv.Perm (Fin 3), ∀ e ∈ P, p (c e) = z e := by
  obtain ⟨p,h⟩ := Precolor.match_labels (f := fun x : P => c x) (g := fun x : P => z x)
    (fun x y h => Subtype.ext (hc x.2 y.2 h)) (fun x y h => Subtype.ext (hz x.2 y.2 h))
  exact ⟨p,fun e he => h ⟨e,he⟩⟩

omit [DecidableEq E] in
/-- The order for a given omitted label can exchange the two bits. -/
theorem Orders.relabel (H : Orders g D c) (p : Equiv.Perm (Fin 3)) :
    Orders g D (p ∘ c) := by
  obtain ⟨x,hx,h⟩ := H
  let y (r : Fin 3) (e : E) :=
    if p (r+1) = p r + 1 then x r e else !(x r e)
  refine ⟨fun i => y (p.symm i),?_,?_⟩
  · intro i b
    obtain ⟨r,rfl⟩ := p.surjective i
    simp only [p.symm_apply_apply]
    by_cases he : p (r+1) = p r + 1
    · simpa [y,he] using hx r b
    have heq : color (y r) b = color (x r) (!b) := by
      ext e
      cases b <;> simp [color,y,he]
    rw [heq]
    exact hx r (!b)
  intro i e hd hn
  obtain ⟨r,rfl⟩ := p.surjective i
  have hn' : c e ≠ r := fun he => hn (congrArg p he)
  simp only [p.symm_apply_apply]
  simp only [y,h r e hd hn',Function.comp_apply]
  split
  · next he => rw [← he]; simp
  next he =>
    by_cases h' : c e = r+1
    · simp [h',he]
    have hp : p (c e) = p r + 1 := by
      let v := p.symm (p r + 1)
      have hv : v ≠ r := fun t => (by decide : ∀ j : Fin 3, j + 1 ≠ j) (p r)
        (by rw [← p.apply_symm_apply (p r + 1)]; exact congrArg p t)
      have hv' : v ≠ r+1 := fun t => he (by rw [← t]; exact p.apply_symm_apply _)
      have hv'' : c e = v := (by decide : ∀ r u v : Fin 3,
        u ≠ r → u ≠ r+1 → v ≠ r → v ≠ r+1 → u = v) r _ _ hn' h' hv hv'
      rw [hv'']
      exact p.apply_symm_apply _
    simp [hp,h']

/-- The labels on P can be prescribed. They must separate the
members of P that occur in each group. -/
def Flexible (g : E → V × V) (G : J → Finset E) (P : Finset E) : Prop :=
  (∀ i j, ∀ e ∈ G i, e ∈ G j → i = j) ∧ (∀ j, (G j).card ≤ 3) ∧
  ∀ z : E → Fin 3, (∀ j, Set.InjOn z ↑(G j ∩ P)) →
    ∃ D c, Orders g D c ∧ (∀ j, Set.InjOn c (G j)) ∧
      (∀ j, G j ⊆ D) ∧ ∀ e ∈ P, e ∈ D ∧ c e = z e

/-- Any one group can receive its labels last. -/
theorem GroupOrders.expose (H : GroupOrders g G) (hp : P = ∅ ∨ ∃ j, P ⊆ G j) :
    Flexible g G P := by
  obtain ⟨hd,D,c,h,hc,hD⟩ := H
  refine ⟨hd,fun j => ?_,fun z hz => ?_⟩
  · rw [← card_image_of_injOn (hc j)]
    simpa using card_le_univ ((G j).image c)
  rcases hp with rfl|⟨j,hj⟩
  · exact ⟨D,c,h,hc,hD,by simp⟩
  have he := hz j
  rw [inter_eq_right.mpr hj] at he
  obtain ⟨p,hp⟩ := agree ((hc j).mono hj) he
  exact ⟨D,p ∘ c,h.relabel p,fun i => p.injective.comp_injOn (hc i),hD,
    fun e he => ⟨hD j (hj he),hp e he⟩⟩

/-- Forget the right to prescribe the labels. -/
theorem Flexible.close (H : Flexible g G P) : GroupOrders g G := by
  obtain ⟨hd,hs,h⟩ := H
  obtain ⟨z,hz,_⟩ := Precolor.two_families (by decide : 0 < 3) hs hs hd hd
  obtain ⟨D,c,ho,hc,hD,_⟩ := h z (fun j => (hz j).mono inter_subset_left)
  exact ⟨hd,D,c,ho,hc,hD⟩

variable [Fintype V] [DecidableEq V] {t : Hub → V}

/-- Prescribe arbitrary distinct labels on the second group. The
first group keeps three distinct labels of its own. -/
theorem shore_expose
    (hw : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      6 ≤ (border g S).card + (univ.filter fun w => t w ∈ S).card)
    (hr : ∀ v, incidences g t (fun _ => true) (fun _ => true) true v = 6)
    (ha : A.card ≤ 3) (hb : B.card ≤ 3) (hd : Disjoint A B)
    (hz : Set.InjOn z B) :
    ∃ c : E → Fin 3, Set.InjOn c A ∧ Set.InjOn c B ∧
      Response g t (A ∪ B) c ∧ ∀ e ∈ B, c e = z e := by
  obtain ⟨p,hp⟩ := shore_classes hw
  obtain ⟨c,h₁,h₂,hc⟩ := Precolor.short_groups (t (false,0)) hp ha hb hd
  obtain ⟨u,hu⟩ := agree h₂ hz
  refine ⟨u ∘ c,u.injective.comp_injOn h₁,u.injective.comp_injOn h₂,
    response_of_omissions hr ?_,hu⟩
  intro r
  obtain ⟨q,hq,h⟩ := hc (u.symm r)
  refine ⟨u ∘ q,?_,fun e he hn => congrArg u (h e he ?_)⟩
  · intro i
    convert hq (u.symm i) using 1
    ext e
    simp [Equiv.eq_symm_apply]
  exact fun h' => hn (by simp [h'])

#print axioms shore_expose

end
end RailBridge.SixBlock
