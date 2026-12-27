import TripleLines.FactorPrice

/-!
# Repeated six-edge joins

The side with six connected factors pays for all lost connections.
The other side can be the result of earlier joins.
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V W E F Y : Type} [Fintype V] [DecidableEq V] [Fintype W] [Fintype E]
    [DecidableEq E] [Fintype F] [DecidableEq Y]
    {g : E ⊕ Fin 3 → V × V} {k : E ⊕ Fin 3 → Fin 4}
    {h : F → W × W} {a : Fin 3 → W × W} {r : Fin 3 → F → Bool}

omit [Fintype W] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem price_links (g : E ⊕ Fin 3 → V × V) (a : Fin 3 → W × W)
    (c : V ⊕ W → Y) (hc : ∀ x y, c (.inl x) = c (.inl y)) :
    (changes a (c ∘ Sum.inr)).card ≤ (changes (ends g a) c).card := by
  simp only [changes,card_filter,Fintype.sum_prod_type,Fintype.sum_bool,ends,
    side,Bool.false_eq_true,↓reduceIte,Function.comp_apply]
  refine sum_le_sum fun i _ => ?_
  by_cases h : c (.inr (a i).1) = c (.inr (a i).2)
  · simp [h]
  rw [if_pos h]
  split
  · omega
  split
  · omega
  next h₁ h₂ =>
    exact (h ((not_ne_iff.mp h₂).symm.trans ((hc _ _).trans (not_ne_iff.mp h₁)))).elim

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] in
private theorem outside_change (q : Fin 3 → F ⊕ Fin 3 → Bool)
    (ht : SixRows (Sum.elim h a) q) (f : W → Y)
    (hf : 0 < (changes a f).card) : 0 < (changes h f).card := by
  obtain ⟨i,hi⟩ := card_pos.mp hf
  let b w := decide (f w = f (a i).2)
  have hn : PathSubtour.Nonconstant b :=
    ⟨(a i).1,(a i).2,by simp [b,(mem_filter.mp hi).2]⟩
  have hl := ht.cuts b hn
  have he : boundary (Sum.elim h a) b = (changes h b).card + (changes a b).card := by
    simp [changes_bool,boundary,Fintype.sum_sum_type]
  have h₁ := card_le_univ (changes a b)
  rw [Fintype.card_fin] at h₁
  have h₂ : (changes h b).card ≤ (changes h f).card :=
    change_map f (fun z => decide (z = f (a i).2)) h
  omega

omit [DecidableEq E] [DecidableEq V] in
private theorem outside_cost (hh : ∀ j b, Connected g (color (cut k j) b))
    (hk : Function.Injective (fun u => k (.inr u)))
    (f : Fin 3 × Bool → V ⊕ W → Y)
    (hf : ∀ i, Flat (extend g h a) (color (extendRows (cut k) r i.1) i.2) (f i))
    (hg : ∀ i, Flat g (color (cut k i.1) i.2) (f i ∘ Sum.inl)) :
    let c (x) i := f i x
    (∀ i, Flat (Sum.elim h a) (color (Sum.elim (r i.1) (ports (cut k) i.1)) i.2)
      (f i ∘ Sum.inr)) ∧
    (∑ i, deficit (f i)) = (∑ i, deficit (f i ∘ Sum.inr)) ∧
    (changes (Sum.elim h a) (c ∘ Sum.inr)).card ≤
      (changes h (c ∘ Sum.inr)).card + (changes (ends g a) c).card := by
  intro c
  have hconst (i) (x y) : f i (.inl x) = f i (.inl y) :=
    (hg i).constant (hh _ _) x y
  have link (i : Fin 3 × Bool) (u) (hu : u ∈ color (ports (cut k) i.1) i.2) (b : Bool) :
      f i (.inl (side (g (.inr u)) b)) = f i (.inr (side (a u) b)) :=
    hf i (.inr (.inl (u,b))) (by simpa [color,ports,extendRows] using hu)
  have he (i) : deficit (f i) = deficit (f i ∘ Sum.inr) := by
    obtain ⟨u,hu⟩ := (small_ports hk i).1
    have him : univ.image (f i) = univ.image (f i ∘ Sum.inr) := by
      ext y
      simp only [mem_image,mem_univ,true_and,Function.comp_apply]
      constructor
      · rintro ⟨v|w,rfl⟩
        · exact ⟨_,(link i u hu false).symm.trans (hconst _ _ _)⟩
        exact ⟨w,rfl⟩
      rintro ⟨w,rfl⟩
      exact ⟨.inr w,rfl⟩
    rw [deficit,deficit,him]
  refine ⟨?_,sum_congr rfl (fun i _ => he i),?_⟩
  · rintro i (e|t) he
    · exact hf i (.inr (.inr e)) (by simpa [color,extendRows] using he)
    have ht : t ∈ color (ports (cut k) i.1) i.2 := by simpa [color] using he
    exact (link i t ht false).symm.trans ((hconst i _ _).trans (link i t ht true))
  have hs : (changes (Sum.elim h a) (c ∘ Sum.inr)).card =
      (changes h (c ∘ Sum.inr)).card + (changes a (c ∘ Sum.inr)).card := by
    simp [changes,card_filter,Fintype.sum_sum_type]
  exact hs.le.trans (Nat.add_le_add_left (price_links g a c
    (fun u v => funext fun i => hconst i u v)) _)

/-- The host test costs at most one unit per changed link or internal
host edge. The other piece pays three units per lost connection. -/
theorem factor_charge (hp : Proper g k)
    (hh : ∀ j b, Connected g (color (cut k j) b))
    (hc : ∀ b, (∀ t, 2 ≤ minority b t) → ∀ d,
      4 ≤ ((univ.filter fun e => k e ≠ d) ∩ changes g b).card)
    (hs : Function.Injective (fun t : Fin 3 × Bool => side (g (.inr t.1)) t.2))
    (hk : Function.Injective (fun u => k (.inr u)))
    (hb : SixRows (Sum.elim h a) (fun j => Sum.elim (r j) (ports (cut k) j)))
    (P : Finset (E ⊕ Fin 3 × Bool ⊕ F)) (f : Fin 3 × Bool → V ⊕ W → Y)
    (hf : ∀ i e, e ∈ color (extendRows (cut k) r i.1) i.2 ∨ e ∉ P →
      f i (extend g h a e).1 = f i (extend g h a e).2) :
    ∃ (w : Fin 3 × Bool → W → Y) (m : ℕ),
      (∀ i, Flat (Sum.elim h a) (color (Sum.elim (r i.1) (ports (cut k) i.1)) i.2) (w i)) ∧
      (∑ i, deficit (f i)) ≤ (∑ i, deficit (w i)) + m ∧
      (changes (Sum.elim h a) (fun v i => w i v)).card + 3 * m ≤ P.card ∧
      (0 < m → 2 * m + 4 ≤ P.card) := by
  classical
  have ht := hp.factor_rows hh
  have hflat (i) : Flat (extend g h a) (color (extendRows (cut k) r i.1) i.2) (f i) :=
    fun e he => hf i e (.inl he)
  obtain ⟨φ,B,hφ,hd,hB,hm,hm'⟩ := coarsen_pairs hk ht f hflat
  let c x i := f i x
  let q (t : Fin 3 × Bool → Y) i := φ i (t i)
  let u := (changes (g ∘ Sum.inl) (c ∘ Sum.inl)).card
  let v := (changes h (c ∘ Sum.inr)).card
  let l := (changes (ends g a) c).card
  have hsub : changes (extend g h a) c ⊆ P := by
    intro e he
    by_contra hn
    exact (mem_filter.mp he).2 (funext fun i => hf i e (Or.inr hn))
  have hcst : u + v + l ≤ P.card := by
    refine le_trans (le_of_eq ?_) (card_le_card hsub)
    simp only [u,v,l,changes,card_filter,Fintype.sum_sum_type,ends,extend,Function.comp_apply]
    omega
  have hm3 : B.card ≤ 3 := hm.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have charge (hpos : 0 < B.card) : 2 * B.card + 3 ≤ u :=
    split_price hp hc hs hk ht (fun i => f i ∘ Sum.inl)
      (fun i e he => hflat i (.inl e) (by simpa [color,extendRows] using he)) B hpos hm3 hB
  obtain ⟨hw,he,hprice⟩ := outside_cost hh hk
    (fun i => φ i ∘ f i) (fun i => (hflat i).comp _) hφ
  refine ⟨fun i => φ i ∘ f i ∘ Sum.inr,B.card,hw,hd.trans (Nat.add_le_add_right he.le _),?_,?_⟩
  · have hu : 3 * B.card ≤ u := by
      by_cases hpos : 0 < B.card
      · have := charge hpos
        omega
      omega
    have hv : (changes h (q ∘ c ∘ Sum.inr)).card ≤ v := change_map _ q _
    have hl : (changes (ends g a) (q ∘ c)).card ≤ l := change_map _ q _
    exact (Nat.add_le_add (hprice.trans (Nat.add_le_add hv hl)) hu).trans
      (by omega : v + l + u ≤ P.card)
  intro hpos
  have hu := charge hpos
  have hv : 0 < v := outside_change _ hb _ (hpos.trans_le hm')
  omega

/-- With six connected factors in the new piece, each insertion
preserves the reserve. No assumption on paths in prior pieces occurs. -/
theorem SixRows.factor_join (hp : Proper g k)
    (hh : ∀ j b, Connected g (color (cut k j) b))
    (hc : ∀ b, (∀ t, 2 ≤ minority b t) → ∀ d,
      4 ≤ ((univ.filter fun e => k e ≠ d) ∩ changes g b).card)
    (hs : Function.Injective (fun t : Fin 3 × Bool => side (g (.inr t.1)) t.2))
    (hk : Function.Injective (fun u => k (.inr u)))
    (hb : SixRows (Sum.elim h a) (fun j => Sum.elim (r j) (ports (cut k) j))) :
    SixRows (PairRank.extend g h a) (extendRows (cut k) r) := by
  refine ⟨join_even (hp.factor_rows hh) hb,?_⟩
  intro Z _ P f hf
  obtain ⟨w,m,hw,hd,hpay,hsplit⟩ := factor_charge hp hh hc hs hk hb P f hf
  rcases test_changes (k := Sum.elim h a) (q := fun j => Sum.elim (r j) (ports (cut k) j))
    hb.budget w hw with h|h
  · by_cases hpos : 0 < m
    · have := hsplit hpos
      omega
    omega
  omega

#print axioms factor_charge
#print axioms SixRows.factor_join

end
end RailBridge.PairRank
