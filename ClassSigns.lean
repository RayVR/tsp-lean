import ClassObstruction

/-!
# The sign of six perfect matchings in one cycle double cover

Use the six coordinates of the matching complements as bits of a class name.
An edge has four nonzero coordinates. The parity of its ordered pairs is zero.
The local test with this bilinear form counts the signs of the three index pairs.
-/

namespace RailBridge.CycleClasses

open Finset Binary Paired

local notation "𝔽" => ZMod 2
variable {n : ℕ}

/-- Parity of the pairs of selected positions with the first before the second. -/
def earlier (x y : Fin n → 𝔽) : 𝔽 :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), x p.1 * y p.2

private theorem earlier_add (x y z : Fin n → 𝔽) :
    earlier (x + y) z = earlier x z + earlier y z := by
  simp [earlier,add_mul,sum_add_distrib]

private theorem add_earlier (x y z : Fin n → 𝔽) :
    earlier x (y + z) = earlier x y + earlier x z := by
  simp [earlier,mul_add,sum_add_distrib]

theorem earlier_self (x : Fin n → 𝔽) (w : ℕ) (hw : (univ.filter fun i => x i = 1).card = w) :
    earlier x x = ((w * (w - 1) / 2 : ℕ) : 𝔽) := by
  let S := univ.filter fun i => x i = 1
  let P (p : Fin n × Fin n) := p.1 < p.2
  have he : (S.offDiag.filter P).card = (S.offDiag.filter fun p => ¬P p).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      obtain ⟨⟨ha,hb,hn⟩,hlt⟩ := (show (a ∈ S ∧ b ∈ S ∧ a ≠ b) ∧ a < b by
        simpa [mem_offDiag,P] using h)
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,Ne.symm hn⟩,not_lt.mpr hlt.le⟩
    · rintro ⟨a,b⟩ h
      obtain ⟨⟨ha,hb,hn⟩,hle⟩ := (show (a ∈ S ∧ b ∈ S ∧ a ≠ b) ∧ b ≤ a by
        simpa [mem_offDiag,P] using h)
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,Ne.symm hn⟩,lt_of_le_of_ne hle (Ne.symm hn)⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have hh := filter_card_add_filter_neg_card_eq_card (s := S.offDiag) P
  rw [← he,offDiag_card,show S.card = w from hw,← Nat.mul_sub_one] at hh
  have hcard : (S.offDiag.filter P).card = w * (w-1) / 2 := by omega
  rw [← hcard,earlier]
  have hset : S.offDiag.filter P =
      (univ.filter P).filter (fun p => x p.1 = 1 ∧ x p.2 = 1) := by
    ext ⟨i,j⟩
    simp only [mem_filter,mem_offDiag,mem_univ,true_and,P,S]
    exact ⟨fun ⟨⟨hi,hj,_⟩,hl⟩ => ⟨hl,hi,hj⟩,fun ⟨hl,hi,hj⟩ => ⟨⟨hi,hj,hl.ne⟩,hl⟩⟩
  rw [hset,natCast_card_filter]
  exact sum_congr rfl fun p _ =>
    (show ∀ i j : 𝔽, i*j = if i = 1 ∧ j = 1 then 1 else 0 by decide) _ _

variable {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a b : E → A}

/-- Inversion parity at a cubic vertex with the three index pairs in order z,y,x. -/
def pairSign (x y z : Fin 6 → 𝔽) : 𝔽 :=
  earlier x y + earlier y z + earlier x z

/-- Each edge occurs in two matchings. At each vertex the index pairs partition the six positions.
If one cover generates all six complements, the total sign is even. -/
theorem six_sign (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    (i j k : V → E) (hij : ∀ v, i v ≠ j v) (hik : ∀ v, i v ≠ k v) (hjk : ∀ v, j v ≠ k v)
    (hs : ∀ v, star g v = {i v,j v,k v})
    (x : E → Fin 6 → 𝔽) (hx : ∀ e, (univ.filter fun u => x e u = 1).card = 2)
    (hp : ∀ v, x (i v) + x (j v) + x (k v) = 1)
    (t : A → Fin 6 → 𝔽) (ht : ∀ e, t (a e) + t (b e) = 1 + x e) :
    ∑ v, pairSign (x (j v)) (x (k v)) (x (i v)) = 0 := by
  let f (e : E) (y : A) := earlier (1 + x e) (t y)
  have self (e) : earlier (1 + x e) (1 + x e) = 0 := by
    have hh := filter_card_add_filter_neg_card_eq_card (s := univ) (fun u => x e u = 1)
    rw [hx,card_univ,Fintype.card_fin] at hh
    have hw : (univ.filter fun u => (1 + x e) u = 1).card = 4 := by
      convert show (univ.filter fun u => ¬x e u = 1).card = 4 by omega using 2
      ext u
      simp only [mem_filter,mem_univ,true_and,Pi.add_apply,Pi.one_apply]
      exact (show ∀ v : 𝔽, 1+v = 1 ↔ ¬v = 1 by decide) _
    rw [earlier_self _ _ hw]
    decide
  have he (e) : f e (a e) = f e (b e) := by
    have hz : f e (a e) + f e (b e) = 0 := by
      unfold f
      rw [← add_earlier,ht,self]
    exact (show ∀ x y : 𝔽, x+y = 0 → x=y by decide) _ _ hz
  have hf (v y) : f (i v) y + f (j v) y + f (k v) y = 0 := by
    unfold f
    rw [← earlier_add,← earlier_add]
    have hsum : 1 + x (i v) + (1 + x (j v)) + (1 + x (k v)) = 0 := by
      calc
        _ = (1 + 1 : Fin 6 → 𝔽) + (1 + (x (i v) + x (j v) + x (k v))) := by ac_rfl
        _ = 0 := by rw [hp,CharTwo.add_self_eq_zero]
    rw [hsum]
    simp [earlier]
  have hu := class_obstruction hd h f he i j k hij hik hjk hs hf
  have hv : ∑ _ : V, (1 : 𝔽) = 0 := by
    refine Eq.trans ?_ (sum_stars g (fun _ => 1))
    apply sum_congr rfl
    intro v _
    simp [hs,hij,hik,hjk]
    decide
  refine Eq.trans ?_ (show (∑ v, (f (i v) (a (j v)) + f (i v) (b (j v)))) +
      ∑ _ : V, (1 : 𝔽) = 0 by rw [hu,hv,zero_add])
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  have h1 : 1 + x (i v) = x (j v) + x (k v) := by
    rw [← hp v,add_right_comm,add_right_comm (x (i v)) (x (j v)),CharTwo.add_self_eq_zero,zero_add]
  have h2 : 1 + x (j v) = x (i v) + x (k v) := by
    rw [← hp v,add_right_comm,add_assoc (x (i v)) (x (j v)),CharTwo.add_self_eq_zero,add_zero]
  unfold f pairSign
  rw [← add_earlier,ht,h1,h2,earlier_add,add_earlier,add_earlier,
    earlier_self _ _ (hx (k v)),show ((2 * (2 - 1) / 2 : ℕ) : 𝔽) = 1 by decide]
  simp only [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  ac_rfl

#print axioms six_sign

end RailBridge.CycleClasses
