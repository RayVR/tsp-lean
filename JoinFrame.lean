import FramePatch

/-!
# Stars after identification of the ports

Each cubic edge identifies two ports. Its four arms give the full star at
the shared vertex. Each other vertex keeps its star in one piece.
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

variable {B E I L : Type} [Fintype B] [DecidableEq B] [DecidableEq E]
    [DecidableEq I] [Fintype L] [DecidableEq L]
    {d : B × Fin 3 ≃ E × Bool} {g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)}
    {arm : Fin 3 → Bool → L}

def place (d : B × Fin 3 ≃ E × Bool) (b : B) : Fin 3 ⊕ I → E ⊕ (B × I) :=
  Sum.elim (fun j => .inl (d (b,j)).1) (fun i => .inr (b,i))

def network (d : B × Fin 3 ≃ E × Bool) (g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I))
    (e : B × L) : (E ⊕ (B × I)) × (E ⊕ (B × I)) :=
  (place d e.1 (g e.2).1,place d e.1 (g e.2).2)

def lead (d : B × Fin 3 ≃ E × Bool) (arm : Fin 3 → Bool → L)
    (e : E) (u : Socket) : B × L :=
  let v := d.symm (e,u.1)
  (v.1,arm v.2 u.2)

def localAt (b : B) : E ⊕ (B × I) → Option I :=
  Sum.elim (fun _ => none) (fun p => if b = p.1 then some p.2 else none)

def outer : E ⊕ (B × I) → Option E := Sum.elim some (fun _ => none)

omit [Fintype B] [DecidableEq B] [DecidableEq E] [DecidableEq I] in
theorem place_eq (b b' : B) (x : Fin 3 ⊕ I) (i : I) :
    place d b x = .inr (b',i) ↔ b = b' ∧ x = .inr i := by
  cases x <;> simp [place]

theorem star_inside (d : B × Fin 3 ≃ E × Bool) (g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I))
    (b : B) (i : I) :
    star (network d g) (.inr (b,i)) = (star g (.inr i)).image (b,·) := by
  ext ⟨a,l⟩
  by_cases h : a = b
  · subst a
    simp [Paired.star,network,place_eq]
  · simp [Paired.star,network,place_eq,h,Ne.symm h]

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem Piece.lead_inj (h : Piece g arm) (d : B × Fin 3 ≃ E × Bool) (e : E) :
    Function.Injective (lead d arm e) := by
  intro u v he
  have hb := congrArg Prod.fst he
  have ha := congrArg Prod.snd he
  dsimp [lead] at hb ha
  have hport (j : Fin 3) (q : Bool) : (g (arm j q)).1 = .inl j := by
    have hm : arm j q ∈ star g (.inl j) := h.ports j ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨i,hi⟩ := h.end_in (arm j q)
    simpa [Paired.star,hi] using hm
  have hj : (d.symm (e,u.1)).2 = (d.symm (e,v.1)).2 :=
    Sum.inl.inj (α := Fin 3) (β := I)
      ((hport _ _).symm.trans ((congrArg (fun l => (g l).1) ha).trans (hport _ _)))
  refine Prod.ext (congrArg Prod.snd (d.symm.injective (Prod.ext hb hj))) ?_
  rw [hj] at ha
  exact h.inj _ ha

theorem Piece.star_outside (h : Piece g arm) (d : B × Fin 3 ≃ E × Bool) (e : E) :
    star (network d g) (.inl e) = univ.image (lead d arm e) := by
  ext ⟨b,l⟩
  constructor
  · intro hu
    obtain ⟨i,hi⟩ := h.end_in l
    have h₁ : place d b (g l).1 = Sum.inl e := by
      simpa [Paired.star,network,hi,show place d b (.inr i) = .inr (b,i) from rfl] using hu
    rcases hl : (g l).1 with j|i
    · rw [hl] at h₁
      have he : (d (b,j)).1 = e := Sum.inl.inj h₁
      have hm : l ∈ star g (.inl j) := by simp [Paired.star,hl,hi]
      rw [h.ports] at hm
      obtain ⟨v,_,hv⟩ := mem_image.mp hm
      refine mem_image.mpr ⟨((d (b,j)).2,v),mem_univ _,?_⟩
      simp [lead,← he,hv]
    · simp [hl,place] at h₁
  · intro hu
    obtain ⟨⟨p,q⟩,_,hv⟩ := mem_image.mp hu
    rw [← hv]
    rcases hd : d.symm (e,p) with ⟨a,j⟩
    have hmem : arm j q ∈ star g (.inl j) := by
      rw [h.ports]
      exact mem_image_of_mem _ (mem_univ _)
    have hp : d (a,j) = (e,p) := (d.symm_apply_eq.mp hd).symm
    obtain ⟨i,hi⟩ := h.end_in (arm j q)
    have hl : (g (arm j q)).1 = .inl j := by simpa [Paired.star,hi] using hmem
    simp [Paired.star,network,lead,hd,hl,hi,place,hp]

omit [Fintype B] [DecidableEq E] [DecidableEq I] in
theorem localAt_iff (b : B) (s : E ⊕ (B × I)) (i : I) :
    localAt b s = some i ↔ s = .inr (b,i) := by
  rcases s with e | ⟨c,j⟩
  · simp [localAt]
  by_cases h : b = c
  · subst c
    simp [localAt]
  simp [localAt,h,Ne.symm h]

theorem near_piece {s t : E ⊕ (B × I)} (hn : s ≠ t)
    (h : (star (network d g) s ∩ star (network d g) t).Nonempty) (b : B) :
    Near g (localAt b s) (localAt b t) := by
  intro i j hi hj
  rw [localAt_iff] at hi hj
  subst s t
  rw [star_inside,star_inside] at h
  obtain ⟨e,he⟩ := h
  obtain ⟨a,ha,hb⟩ := mem_image.mp (mem_inter.mp he).1
  obtain ⟨c,hc,hd⟩ := mem_image.mp (mem_inter.mp he).2
  have heq : a = c := congrArg Prod.snd (hb.trans hd.symm)
  exact ⟨fun h => hn (h ▸ rfl),a,mem_inter.mpr ⟨ha,heq.symm ▸ hc⟩⟩

#print axioms Piece.star_outside
#print axioms near_piece
end
end RailBridge.Branch
