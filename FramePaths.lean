import FramePaint

/-!
# Paths through the cubic graph

For each color, connect all its incident vertices in one piece.
Each free cable carries that color. Each other cable of the connection
has the same sign at its two ends. This sign selects the color.
-/
namespace RailBridge.Branch
open Finset Paired PairRank
noncomputable section
variable {B E I L : Type} [Fintype B] [Fintype E] [Fintype L]
  [DecidableEq E] [DecidableEq L] [DecidableEq B] [DecidableEq I]
  {d : B × Fin 3 ≃ E × Bool} {g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)}
  {arm : Fin 3 → Bool → L} {s : Option E} {k : ℕ}
  {y : B → Menu → L → Bool}

omit [Fintype B] [DecidableEq B] in
private theorem socket_color (h : Piece g arm)
    (hp : ∀ b m j v, y b m (arm j v) = socketBit m j v)
    (F : Frame d s k) (x : Draw E k) (z : E → Bool) (c : Bool)
    (b : B) (j : Fin 3)
    (hc : (d (b,j)).1 ∉ F.M x.1 ∨ F.sign x.1 b = c) :
    ∃ l ∈ star g (.inl j), y b (pick F (bias F z) b x) l = (c ^^ F.sign x.1 b) := by
  let m := pick F (bias F z) b x
  have hm : j ≠ m.1 ∨ F.sign x.1 b = c := hc.imp_left (mt (F.unique x.1 b j).mpr)
  have aux : ∃ v, socketBit m j v = (c ^^ F.sign x.1 b) := by
    exact (show ∀ a : Menu, ∀ u : Fin 3, ∀ c f : Bool, u ≠ a.1 ∨ f = c →
      ∃ v, socketBit a u v = (c ^^ f) by decide) m j c (F.sign x.1 b) hm
  obtain ⟨v,hv⟩ := aux
  rw [h.ports]
  exact ⟨_,mem_image_of_mem (arm j) (mem_univ v),(hp b m j v).trans hv⟩

theorem paint_paths (h : Piece g arm) (F : Frame d s k) (z : E → Bool)
    (hp : ∀ b m j v, y b m (arm j v) = socketBit m j v)
    (hl : ∀ b m c (f : Fin 3 ⊕ I → Bool), Flat g (color (y b m) c) f → ∀ v,
      (∃ e ∈ star g v, y b m e = c) → f v = f (.inl (m.1+1)))
    (x : Draw E k) (c : Bool) (f : E ⊕ (B × I) → Bool)
    (hf : Flat (network d g) (color (paint F z y x) c) f) :
    ∀ u v, (∃ e ∈ star (network d g) u, paint F z y x e = c) →
      (∃ e ∈ star (network d g) v, paint F z y x e = c) → f u = f v := by
  let m := fun b => pick F (bias F z) b x
  let r := fun b => f (place d b (.inl ((m b).1+1)))
  have hlift (b : B) (v : Fin 3 ⊕ I)
      (ha : ∃ e ∈ star g v, y b (m b) e = (c ^^ F.sign x.1 b)) :
      f (place d b v) = r b := by
    apply hl b (m b) (c ^^ F.sign x.1 b) (f ∘ place d b) _ v ha
    intro l hmem
    apply hf (b,l)
    have he := (mem_filter.mp hmem).2
    exact mem_filter.mpr ⟨mem_univ _,by
      change (y b (m b) l ^^ F.sign x.1 b) = c
      simp [he]⟩
  have arm_eq (e : E) (u : Bool)
      (hc : e ∉ F.M x.1 ∨ F.sign x.1 (d.symm (e,u)).1 = c) :
      f (.inl e) = r (d.symm (e,u)).1 := by
    rcases hd : d.symm (e,u) with ⟨b,j⟩
    rw [hd] at hc
    have he := (d.symm_apply_eq.mp hd).symm
    have hu := hlift b (.inl j) (socket_color h hp F x z c b j (by simpa [he] using hc))
    simpa [place,he] using hu
  have hr : ∀ a b, r a = r b := by
    apply F.join x.1 c r
    intro e he
    rcases mem_union.mp he with he|he
    · exact (arm_eq e false (.inl (mem_compl.mp he))).symm.trans
        (arm_eq e true (.inl (mem_compl.mp he)))
    obtain ⟨he,hne,hc⟩ := mem_filter.mp he
    have heq := (F.equal x.1 e he).mpr hne
    exact (arm_eq e false (.inr hc)).symm.trans (arm_eq e true (.inr (heq.symm.trans hc)))
  have group (v : E ⊕ (B × I)) (a : B × L)
      (hv : a ∈ star (network d g) v) (ha : paint F z y x a = c) :
      f v = r a.1 := by
    rcases a with ⟨b,l⟩
    have hyl : y b (m b) l = (c ^^ F.sign x.1 b) := by
      change (y b (m b) l ^^ F.sign x.1 b) = c at ha
      rw [← ha]
      simp
    have hne : (g l).1 ≠ (g l).2 := by
      intro he
      simp [Paired.star,network,he] at hv
    have haux : f (place d b (g l).1) = r b :=
      hlift b _ ⟨l,by simp [Paired.star,Ne.symm hne],hyl⟩
    by_cases hu : (network d g (b,l)).1 = v
    · rw [← hu]
      exact haux
    have hu' : (network d g (b,l)).2 = v := by simpa [Paired.star,hu] using hv
    rw [← hu']
    exact (hf (b,l) (mem_filter.mpr ⟨mem_univ _,ha⟩)).symm.trans haux
  rintro u v ⟨a,hu,hua⟩ ⟨b,hv,hvb⟩
  exact (group u a hu hua).trans ((hr a.1 b.1).trans (group v b hv hvb).symm)

#print axioms paint_paths
end
end RailBridge.Branch
