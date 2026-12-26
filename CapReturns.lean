import CapTranslations

/-!
# A return to a label absent from the other word

The cut at an absent label has four or more sides in one short word.
Two consecutive sides then go out and back. A choice of doubled row
on these sides can join their endpoints in all three rows.
-/

namespace RailBridge.CapWord.Klein
open Finset Binary PathSubtour

variable {V I J : Type} {U : Word I V} {W : Word J V}

def Lock (U : Word I V) (i : I) (f : V → Bool) : Prop :=
  U.pos (U.next (U.next i)) = U.pos i → f (U.pos i) = f (U.pos (U.next i))

def Spans (U : Word I V) (W : Word J V) (i : I) : Prop :=
  ∀ f : V → Bool, Lock U i f → (∀ j, f (W.pos j) = f (W.pos (W.next j))) →
    ∀ a b, f a = f b

private theorem word_constant (f : V → Bool) (hf : ∀ j, f (W.pos j) = f (W.pos (W.next j))) :
    ∀ j k, f (W.pos j) = f (W.pos k) := by
  intro j k
  have h := W.cyclic (fun i => if f (W.pos i) then 1 else 0)
    (fun i => by dsimp only; rw [hf i]) j k
  cases hj : f (W.pos j) <;> cases hk : f (W.pos k) <;> simp [hj,hk] at h ⊢

variable [Fintype I] [Fintype J]

private theorem short_return [Fintype V] [DecidableEq V] [Nontrivial V]
    (h : Cuts U W) (hn : Fintype.card I ≤ 5) {v : V} (hv : ∀ j, W.pos j ≠ v) :
    ∃ i, U.pos i = v ∧ U.pos (U.next i) ≠ v ∧ U.pos (U.next (U.next i)) = v := by
  obtain ⟨w,hw⟩ := exists_ne v
  let S := ({v} : Finset V)ᶜ
  have he := h {v} (singleton_nonempty _) ⟨w,by simpa⟩
  have hf := h S ⟨w,by simpa [S]⟩ ⟨v,by simp [S]⟩
  have hz : exits W {v} = 0 := by simp [exits,hv]
  have hw' : exits W S = 0 := by simp [exits,S,hv]
  have hu := visits_two h hv
  by_contra! ha
  have hl : exits U {v} + exits U S + visits U v ≤ Fintype.card I := by
    unfold exits visits
    rw [← Equiv.sum_comp U.next.symm (fun i => if U.pos i ∈ ({v} : Finset V) ∧
      U.pos (U.next i) ∉ ({v} : Finset V) then 1 else 0),
      card_filter,← sum_add_distrib,← sum_add_distrib]
    simp only [Equiv.apply_symm_apply,S,mem_compl,mem_singleton,not_not]
    refine (sum_le_sum (g := fun _ => (1 : ℕ)) ?_).trans (by simp)
    intro i _
    specialize ha (U.next.symm i)
    rw [Equiv.apply_symm_apply] at ha
    split_ifs <;> first | decide | tauto
  omega

theorem reserve [Fintype V] [DecidableEq V] [Nonempty I] [Nonempty J]
    (h : Cuts U W) (hn : Fintype.card I ≤ 5) : ∃ i, Spans U W i := by
  by_cases hs : Function.Surjective W.pos
  · obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨i,?_⟩
    intro f _ hf a b
    obtain ⟨j,rfl⟩ := hs a
    obtain ⟨k,rfl⟩ := hs b
    exact word_constant f hf j k
  unfold Function.Surjective at hs
  push_neg at hs
  obtain ⟨v,hv⟩ := hs
  obtain ⟨j⟩ := ‹Nonempty J›
  letI : Nontrivial V := ⟨_,_,hv j⟩
  obtain ⟨i,hi,hi',hi''⟩ := short_return h hn hv
  have hp := only_missing h hn hv
  obtain ⟨k,hk⟩ := hp _ hi'
  refine ⟨i,?_⟩
  intro f hl hf a b
  have he (u) : f u = f (W.pos k) := by
    by_cases hu : u = v
    · rw [hu,← hi,hk]
      exact hl (hi''.trans hi.symm)
    obtain ⟨l,rfl⟩ := hp _ hu
    exact word_constant f hf l k
  exact (he a).trans (he b).symm

def crossing (W : Word J V) (f : V → Bool) : Finset J :=
  univ.filter fun j => f (W.pos j) ≠ f (W.pos (W.next j))

@[simp] theorem mem_crossing {f : V → Bool} {j : J} :
    j ∈ crossing W f ↔ f (W.pos j) ≠ f (W.pos (W.next j)) := by simp [crossing]

omit [Fintype I] in
theorem Spans.two [Fintype V] [DecidableEq V] {i : I} (h : Spans U W i)
    {f : V → Bool} (hl : Lock U i f) (hn : Nonconstant f) : 2 ≤ (crossing W f).card := by
  have hp : 0 < (crossing W f).card := by
    by_contra! he
    obtain ⟨a,b,hab⟩ := hn
    apply hab
    apply h f hl _ a b
    intro j
    by_contra hj
    exact (not_lt_of_ge he) (card_pos.mpr ⟨j,mem_crossing.mpr hj⟩)
  let S := univ.filter fun v => f v = true
  have he := exits_cross W S
  have eq (a) : decide (a ∈ S) = f a := by simp [S]
  simp only [eq,← card_filter] at he
  change (crossing W f).card = _ at he
  omega

private theorem xor_equal : ∀ a b c d : Bool,
    (a ≠ b ↔ c ≠ d) ↔ xor a c = xor b d := by decide

theorem Spans.determine {i : I} (h : Spans U W i) {f g : V → Bool}
    (hf : Lock U i f) (hg : Lock U i g) (he : crossing W f = crossing W g) :
    crossing U f = crossing U g := by
  have hl : Lock U i (fun a => xor (f a) (g a)) := by
    intro hh
    simp only [hf hh,hg hh]
  have hm (j) : xor (f (W.pos j)) (g (W.pos j)) =
      xor (f (W.pos (W.next j))) (g (W.pos (W.next j))) := by
    rw [← xor_equal,← mem_crossing,← mem_crossing,he]
  ext l
  rw [mem_crossing,mem_crossing,xor_equal]
  exact h _ hl hm _ _

def CutsAt (U : Word I V) (W : Word J V) (i : I) (j : J) (A : Finset I) (B : Finset J) : Prop :=
  ∃ f : V → Bool, Nonconstant f ∧ Lock U i f ∧ Lock W j f ∧
    crossing U f = A ∧ crossing W f = B

theorem coupled [Fintype V] [DecidableEq V] {i : I} {j : J}
    (hi : Spans U W i) (hj : Spans W U j) : Coupled (CutsAt U W i j) := by
  constructor
  · rintro _ _ ⟨f,hf,_,hl,rfl,_⟩
    exact hj.two hl hf
  · rintro _ _ ⟨f,hf,hl,_,_,rfl⟩
    exact hi.two hl hf
  · rintro _ _ _ ⟨f,_,_,hl,rfl,rfl⟩ ⟨g,_,_,hk,he,rfl⟩
    exact hj.determine hl hk he.symm
  rintro _ _ _ ⟨f,_,hl,_,rfl,rfl⟩ ⟨g,_,hk,_,rfl,he⟩
  exact hi.determine hl hk he.symm

private theorem bonuses : ∀ a b : Tint, a ≠ b → ∃ u v : Fin 3, ∀ r,
    useSide a u r = 0 → useSide b v r = 0 → False := by decide

omit [Fintype I] in
private theorem protect {x : I → Tint} (hx : ∀ i, x i ≠ x (U.next i))
    (i : I) (t : Tint) (b : Fin 3) : ∃ d : I → Fin 3,
      ∀ f : V → Bool, ∀ r, (∀ l, 0 < useSide (x l + t) (d l) r →
        f (U.pos l) = f (U.pos (U.next l))) →
        Lock U i f ∧ ∀ l, f (U.pos l) ≠ f (U.pos (U.next l)) → useSide (x l + t) b r = 0 := by
  classical
  by_cases hu : U.pos (U.next (U.next i)) = U.pos i
  · obtain ⟨u,v,hh⟩ := bonuses (x i + t) (x (U.next i) + t) (by simpa using hx i)
    have hn : U.next i ≠ i := fun he => hx i (congrArg x he.symm)
    let d := fun l => if l = i then u else if l = U.next i then v else b
    refine ⟨d,?_⟩
    intro f r hf
    have h : f (U.pos i) = f (U.pos (U.next i)) := by
      by_contra hne
      apply hh r
      · simpa [d] using Nat.eq_zero_of_not_pos (mt (hf i) hne)
      have hk : f (U.pos (U.next i)) ≠ f (U.pos (U.next (U.next i))) := by
        rw [hu]
        exact Ne.symm hne
      simpa [d,hn] using Nat.eq_zero_of_not_pos (mt (hf (U.next i)) hk)
    refine ⟨fun _ => h,?_⟩
    intro l hl
    have h₁ : l ≠ i := by rintro rfl; exact hl h
    have h₂ : l ≠ U.next i := by
      rintro rfl
      rw [hu] at hl
      exact hl h.symm
    simpa [d,h₁,h₂] using Nat.eq_zero_of_not_pos (mt (hf l) hl)
  exact ⟨fun _ => b, fun _ _ hf => ⟨fun he => (hu he).elim,
    fun l hl => Nat.eq_zero_of_not_pos (mt (hf l) hl)⟩⟩

/-- Each short word has distinct adjacent side colors. A translation
on each word and a choice on the resulting zero sides connect all three
rows. There is no condition on the color sums at a label. -/
theorem connect [Fintype V] [DecidableEq V] [Nonempty I] [Nonempty J]
    (h : Cuts U W) (hn : Fintype.card I ≤ 5) (hm : Fintype.card J ≤ 5)
    {x : I → Tint} {y : J → Tint}
    (hx : ∀ i, x i ≠ x (U.next i)) (hy : ∀ j, y j ≠ y (W.next j)) :
    ∃ (t u : Tint) (b : I → Fin 3) (d : J → Fin 3), ∀ (r : Fin 3) (f : V → Bool),
      (∀ i, 0 < useSide (x i + t) (b i) r → f (U.pos i) = f (U.pos (U.next i))) →
      (∀ j, 0 < useSide (y j + u) (d j) r → f (W.pos j) = f (W.pos (W.next j))) →
      ∀ a c, f a = f c := by
  classical
  obtain ⟨i,hi⟩ := reserve h hn
  obtain ⟨j,hj⟩ := reserve h.swap hm
  obtain ⟨t,p,u,q,hg⟩ := (coupled hi hj).translations hn hm hx hy
  obtain ⟨b,hb⟩ := protect hx i t p
  obtain ⟨d,hd⟩ := protect hy j u q
  refine ⟨t,u,b,d,?_⟩
  intro r f hl hr a c
  by_contra hn'
  obtain ⟨h₁,h₂⟩ := hb f r hl
  obtain ⟨h₃,h₄⟩ := hd f r hr
  exact hg _ _ ⟨f,⟨a,c,hn'⟩,h₁,h₃,rfl,rfl⟩ r
    (fun l hh => h₂ l (mem_crossing.mp hh)) (fun k hh => h₄ k (mem_crossing.mp hh))

#print axioms connect

end RailBridge.CapWord.Klein
