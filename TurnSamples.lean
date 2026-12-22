import TurnEscape
import ThreeMarks

/-!
# Three connected samples at two fixed vertices

The columns of two interlaced vertices and their sum give three samples.
The two colors occur at each of these vertices in each sample.
Each color connects the vertices it visits.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}


variable {s a t : V}

/-- Changes at two interlaced vertices give connected colors.
A component away from the first vertex would have only one possible change.
Reciprocity at the first vertex rules out that change. -/
theorem TurnBasis.regions (h : TurnBasis g p d U) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (ha : contact p d U s a) (hx : Flow g x)
    (ht : ∀ v, v ≠ s → v ≠ a → turn p d v x = 0)
    (c : Bool) (z : V → Bool) (hz : PairRank.Flat g (color (paintBit x) c) z)
    (v : V) (e : E) (he : e ∈ star g v) (hc : paintBit x e = c) : z v = z s := by
  let k (u : V) : ZMod 2 := if z u = z s then 0 else 1
  let w (f : E) : ZMod 2 := if paintBit x f = c then k (g f).1 else 0
  let b : ZMod 2 := if c then 0 else 1
  have hw (u : V) (f : E) (hf : f ∈ star g u) : w f = k u * (x f + b) := by
    have hi : w f = if paintBit x f = c then k u else 0 := by
      by_cases hc' : paintBit x f = c
      · have heq : k (g f).1 = k (g f).2 := by
          unfold k
          rw [hz f (mem_filter.mpr ⟨mem_univ _, hc'⟩)]
        by_cases hf' : (g f).1 = u
        · simp [w,hc',hf']
        have hf'' : (g f).2 = u := by simpa [Paired.star,hf'] using hf
        simp [w,hc',heq,hf'']
      simp [w,hc']
    rw [hi]
    exact (show ∀ (j r : ZMod 2) (c : Bool),
      (if decide (r = 1) = c then j else 0) = j * (r + if c then 0 else 1)
      by decide) _ _ _
  have hm (u : V) (i : Fin 4) : p u i ∈ star g u :=
    (hp u).2 ▸ mem_image_of_mem _ (mem_univ _)
  have hf : Flow g w := by
    apply flow_stars.mpr
    intro u
    rw [sum_congr rfl (hw u),← mul_sum,sum_add_distrib,flow_stars.mp hx u,
      sum_const,hg.degree u]
    simp [show (4 : ℕ) • b = 0 by exact (show ∀ a : ZMod 2, (4 : ℕ) • a = 0 by decide) b]
  have hk : k s = 0 := by simp [k]
  have hs : marks p s w = 0 := by simp [marks,fun i => hw s _ (hm s i),hk]
  have hh (u : V) (hu : u ≠ a) : turn p d u w = 0 := by
    have h' : turn p d u w = k u * turn p d u x := by
      unfold turn marks
      simp only [fun i => hw u _ (hm u i)]
      rw [mul_add (k u) _ b,mul_add (k u) _ b,mul_add (k u) _ b,
        add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,add_add_add_comm _ (k u * b),
        CharTwo.add_self_eq_zero,add_zero]
      ring
    rw [h']
    by_cases he : u = s
    · rw [he,hk,zero_mul]
    rw [ht u he hu,mul_zero]
  have heq := h.read_marks hp hf s
  rw [sum_eq_single a,hs,h.at_contact hp ha,one_mul] at heq
  · have h0 := h.constant hg hl hp hf (fun i => by
      by_cases hi : i = a
      · exact hi.symm ▸ heq.symm
      exact hh _ hi) e (p s 0)
    rw [hw _ _ (hm s 0),hk,zero_mul] at h0
    have hc' : k (g e).1 = k v := by
      by_cases hv : (g e).1 = v
      · rw [hv]
      have hv' : (g e).2 = v := by simpa [Paired.star,hv] using he
      unfold k
      rw [hz e (mem_filter.mpr ⟨mem_univ _,hc⟩),hv']
    simpa [w,hc,hc',k] using h0
  · exact fun u _ hu => by rw [hh _ hu,mul_zero]
  · simp

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem agrees_bit (a b : ZMod 2) (h : decide (a = 1) = decide (b = 1)) : a = b :=
  (show ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b by decide) a b h

omit [Fintype V] in
private theorem mixed (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (h : turn p d s x = 1 ∨ marks p s x = 1) (c : Bool) :
    ∃ f ∈ star g s, paintBit x f = c := by
  by_contra! hn
  have he (i : Fin 4) : paintBit x (p s i) ≠ c := hn _ ((hp s).2 ▸ mem_image_of_mem _ (mem_univ _))
  have hf (i : Fin 4) : x (p s i) = x (p s 0) := agrees_bit _ _
    ((show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ (he i) (he 0))
  simp [turn,marks,hf 1,hf 2,CharTwo.add_self_eq_zero] at h

/-- The marked pair has separation two thirds at each specified vertex.
At each other vertex it has this separation or the star has one color in each sample. -/
theorem three_samples (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : a ≠ s) (ht : t ≠ s)
    (A B : V → E) (hm : ∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) :
    ∃ x : Fin 3 → E → Bool, (∀ i, Parity g (x i)) ∧
      (∀ i c (z : V → Bool), PairRank.Flat g (color (x i) c) z → ∀ u v,
        (∃ e ∈ star g u, x i e = c) → (∃ e ∈ star g v, x i e = c) → z u = z v) ∧
      (∀ i c, ∃ e ∈ star g s, x i e = c) ∧
      (∀ i c, ∃ e ∈ star g a, x i e = c) ∧
      (∀ v, v = s ∨ v = a ∨ v = t → sep (fun _ => 1/3) x (A v) (B v) = 2/3) ∧
      (∀ e f, sep (fun _ => 1/3) x e f ≤ 2/3) ∧
      (∀ v, v ≠ s → v ≠ a → ∀ i, x i (A v) = x i (B v) →
        ∀ e ∈ star g v, x i e = x i (A v)) ∧
      (∀ v, sep (fun _ => 1/3) x (A v) (B v) = 2/3 ∨
        (v ≠ s ∧ v ≠ a ∧ v ≠ t ∧ ∀ i e, e ∈ star g v → x i e = x i (A v))) := by
  choose p hp using fun v => order_marks _ (hg.degree v) (hm v).1 (hm v).2.1 (hm v).2.2
  have hh (v) := And.intro (hp v).1 (hp v).2.1
  obtain ⟨d,U,h,h₁,h₂⟩ := two_contacts hg hl hh ha ht
  let F : Fin 3 → E → ZMod 2 := ![U s,U a,fun e => U s e + U a e]
  let x (i : Fin 3) := paintBit (F i)
  have hf : ∀ i, Flow g (F i) := by
    intro i
    fin_cases i
    · exact (h s).1
    · exact (h a).1
    · exact (h s).1.add (h a).1
  have hz (i : Fin 3) (v : V) (hs : v ≠ s) (hv : v ≠ a) : turn p d v (F i) = 0 := by
    fin_cases i <;> simp [F,turn_add,(h s).2,(h a).2,hs,hv]
  have hsa := h.at_contact hh h₁
  have has := h.at_contact hh (h.contact_symm hh h₁)
  have hst := h.at_contact hh h₂
  have hx (e : E) : x 2 e = (x 0 e ^^ x 1 e) :=
    (show ∀ j k : ZMod 2, decide (j+k = 1) = (decide (j = 1) ^^ decide (k = 1)) by decide)
      (U s e) (U a e)
  have h0 (i : Fin 3) (v : V) (hv : x i (A v) = x i (B v)) : marks p v (F i) = 0 := by
    rw [marks,(hp v).2.2.1,(hp v).2.2.2,agrees_bit _ _ hv,CharTwo.add_self_eq_zero]
  have hsep (v : V) (hv : v = s ∨ v = a ∨ v = t) : sep (fun _ => 1/3) x (A v) (B v) = 2/3 := by
    rw [three_sep hx,if_neg]
    rintro ⟨he,he'⟩
    apply zero_ne_one (α := ZMod 2)
    rcases hv with rfl|rfl|rfl
    · exact (h0 1 _ he').symm.trans has
    · exact (h0 0 _ he).symm.trans hsa
    · exact (h0 0 _ he).symm.trans hst
  have flat (v : V) (hs : v ≠ s) (hv : v ≠ a) (i : Fin 3) (he : x i (A v) = x i (B v))
      (e : E) (he' : e ∈ star g v) : x i e = x i (A v) := by
    have heq := star_flat hh (hf i) v (hz i v hs hv) (h0 i v he) e he'
    simp [x,paintBit,heq,(hp v).2.2.1]
  refine ⟨x,fun i => flow_parity (hf i),?_,?_,?_,hsep,?_,flat,?_⟩
  · intro i c z he
    have hs (v) (hv : ∃ e ∈ star g v, x i e = c) : z v = z s := by
      obtain ⟨e,he',hc⟩ := hv
      exact h.regions hg hl hh h₁ (hf i) (hz i) c z he v e he' hc
    exact fun u v hu hv => (hs u hu).trans (hs v hv).symm
  · intro i c
    apply mixed hh (d := d)
    fin_cases i <;> simp [F,turn_add,(h s).2,(h a).2,ha.symm,has]
  · intro i c
    apply mixed hh (d := d)
    fin_cases i <;> simp [F,turn_add,(h s).2,(h a).2,ha,hsa]
  · intro e f
    rw [three_sep hx]
    split <;> norm_num
  intro v
  by_cases hv : v = s ∨ v = a ∨ v = t
  · exact Or.inl (hsep _ hv)
  rw [not_or,not_or] at hv
  rw [three_sep hx]
  split
  · rename_i h'
    refine Or.inr ⟨hv.1,hv.2.1,hv.2.2,fun i => flat v hv.1 hv.2.1 i ?_⟩
    fin_cases i
    · exact h'.1
    · exact h'.2
    · change x 2 (A v) = x 2 (B v)
      rw [hx,hx,h'.1,h'.2]
  · exact Or.inl rfl

#print axioms three_samples
end
end RailBridge.Turns
