import SixMarks.Extra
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

/-- A rule for the labels on P that permits groups across pieces.
Keep all the sets of G until the final choice of groups. -/
def Flexible (g : E → V × V) (G : J → Finset E) (P : Finset E) : Prop :=
  (∀ i j, ∀ e ∈ G i, e ∈ G j → i = j) ∧
  Precolor.SlotRule (fun z : E → Fin 3 => ∃ D c, Orders g D c ∧
    (∀ j, Set.InjOn c (G j)) ∧ (∀ j, G j ⊆ D) ∧ ∀ e ∈ P, e ∈ D ∧ c e = z e)

/-- One group can receive its labels last. -/
theorem GroupOrders.expose (H : GroupOrders g G) (hp : P = ∅ ∨ ∃ j, P ⊆ G j) :
    Flexible g G P := by
  obtain ⟨hd,D,c,h,hc,hD⟩ := H
  have hi : Set.InjOn c P := by
    rcases hp with rfl|⟨j,hj⟩
    · simp
    exact (hc j).mono hj
  have hs : P.card ≤ 3 := by
    rw [← card_image_of_injOn hi]
    simpa using card_le_univ (P.image c)
  refine ⟨hd,Precolor.SlotRule.one hs (fun z hz => ?_)⟩
  obtain ⟨p,he⟩ := agree hi hz
  refine ⟨D,p ∘ c,h.relabel p,fun i => p.injective.comp_injOn (hc i),hD,?_⟩
  intro e hu
  rcases hp with rfl|⟨j,hj⟩
  · simp at hu
  exact ⟨hD j (hj hu),he e hu⟩

/-- A choice without external groups retains all the initial sets. -/
theorem Flexible.close (H : Flexible g G P) : GroupOrders g G := by
  obtain ⟨hd,h⟩ := H
  obtain ⟨_,⟨D,c,ho,hc,hD,_⟩,_⟩ := h.simultaneous (Z := fun _ : Empty => ∅)
    (by decide) (fun j => nomatch j) (fun j => nomatch j)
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

/-- L records groups on internal links. P records the links
available for groups across pieces. Each label choice must serve
all even requests at the six ports. -/
def PortRule (g : E → V × V) (t : Hub → V) (L : Bool → Finset E) (P : Finset E) :
    Prop :=
  Precolor.SlotRule (fun z : E → Fin 3 => ∃ c : E → Fin 3,
    (∀ b, Set.InjOn c (L b)) ∧ Response g t (L false ∪ L true ∪ P) c ∧ ∀ e ∈ P, c e = z e)

/-- Keep one local triple and expose the second. -/
theorem port_triples {L : Bool → Finset E}
    (hw : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      6 ≤ (border g S).card + (univ.filter fun w => t w ∈ S).card)
    (hr : ∀ v, incidences g t (fun _ => true) (fun _ => true) true v = 6)
    (hc : ∀ b, (L b).card ≤ 3) (hd : Disjoint (L false) (L true)) :
    PortRule g t L (L true) := by
  refine Precolor.SlotRule.one (hc true) ?_
  intro z hz
  obtain ⟨c,h₁,h₂,h,he⟩ := shore_expose hw hr (hc false) (hc true) hd hz
  refine ⟨c,by rintro (_|_); exact h₁; exact h₂,?_,he⟩
  simpa [union_assoc] using h

/-- Expose six links to arbitrary external groups. -/
theorem port_six
    (hw : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      6 ≤ (border g S).card + (univ.filter fun w => t w ∈ S).card)
    (hr : ∀ v, incidences g t (fun _ => true) (fun _ => true) true v = 6)
    (hm : P.card ≤ 6) : PortRule g t (fun _ => ∅) P := by
  obtain ⟨p,hp⟩ := shore_classes hw
  refine (SixMarks.six hp hm).mono ?_
  intro z hz
  refine ⟨z,by simp,?_,fun _ _ => rfl⟩
  simp only [empty_union]
  apply response_of_omissions hr
  intro r
  obtain ⟨q,hq,h,_⟩ := hz r
  exact ⟨q,hq,h⟩

#print axioms port_six

variable {W : Type} [Fintype W] [DecidableEq W] {a : W × Hub ≃ E × Bool}

omit [DecidableEq W] in
private theorem from_omissions (h : SixMarks.Omit (baseSix a) P z) :
    Orders (baseSix a) P z := by
  choose q hq he _ using h
  choose x hx ht using fun r => cyclic_colors (hq r)
  refine ⟨fun r => x r r,fun r => hx r r,?_⟩
  intro r e hu hn
  change x r r e = _
  rw [ht r r e ((he r e hu hn).trans_ne hn),he r e hu hn]

/-- All nine links of the initial network can enter groups across
later pieces. Choose the labels after all replacements. -/
theorem root_nine (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hm : P.card ≤ 9) : Flexible (baseSix a) (fun _ : Empty => ∅) P := by
  refine ⟨(fun i => nomatch i),(SixMarks.nine (six_border h6) hm).mono ?_⟩
  intro z hz
  exact ⟨P,z,from_omissions hz,(fun j => nomatch j),(fun j => nomatch j),fun _ hu => ⟨hu,rfl⟩⟩

#print axioms root_nine

end
end RailBridge.SixBlock
