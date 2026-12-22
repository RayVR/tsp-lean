import EulerBasis

/-!
# Changes of the two allowed transitions

For interlaced vertices `s,r`, change the turn at `r`.
If its alternative has diagonal zero, also change the turn at `s`.
A correction by two initial columns gives the new basis.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem turn_sum (p : V → Fin 4 → E) (d : V → ZMod 2) (i : V)
    (u v w : E → ZMod 2) (a b : ZMod 2) :
    turn p d i (fun e => u e + a * v e + b * w e) =
      turn p d i u + a * turn p d i v + b * turn p d i w := by
  unfold turn marks
  ring

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem marks_sum (p : V → Fin 4 → E) (i : V)
    (u v w : E → ZMod 2) (a b : ZMod 2) :
    marks p i (fun e => u e + a * v e + b * w e) =
      marks p i u + a * marks p i v + b * marks p i w := by
  unfold marks
  ring

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem other_sum (p : V → Fin 4 → E) (d : V → ZMod 2) (U : V → E → ZMod 2)
    (s r i j : V) (a b : V → ZMod 2) :
    other p d (fun j e => U j e + a j * U s e + b j * U r e) i j =
      other p d U i j + a j * other p d U i s + b j * other p d U i r := by
  unfold other
  rw [turn_sum,marks_sum]
  ring

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem turn_flip {k : V → ZMod 2} {i : V} (hh : k i = d i + 1)
    (p : V → Fin 4 → E) (w : E → ZMod 2) :
    turn p k i w = turn p d i w + marks p i w := by
  rw [turn,turn,hh]
  ring

/-- The root gains each new contact of `r`.
A vertex in neither closed neighborhood keeps all its contacts. -/
theorem TurnBasis.change (h : TurnBasis g p d U)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    {s r : V} (hr : contact p d U s r) :
    ∃ k W, TurnBasis g p k W ∧ contact p k W s r ∧
      (∀ v, v ≠ s → ¬ contact p d U s v → contact p d U r v → contact p k W s v) ∧
      ∀ u v, u ≠ s → u ≠ r → ¬ contact p d U s u → ¬ contact p d U r u →
        contact p d U u v → contact p k W u v := by
  let a (j : V) := if other p d U r r = 0 then marks p r (U j) else 0
  let b (j : V) := if other p d U r r = 0 then marks p s (U j) + a j * other p d U s s
    else marks p r (U j)
  let k (i : V) := if i = r ∨ (i = s ∧ other p d U r r = 0) then d i + 1 else d i
  let W (j : V) (e : E) := U j e + a j * U s e + b j * U r e
  have he := hr.2
  have he' := (h.contact_symm hp hr).2
  have kr : k r = d r + 1 := by simp [k]
  have hstay (i : V) (hs : i ≠ s) (hr : i ≠ r) : k i = d i := by simp [k,hs,hr]
  have corr (i j : V) : other p d W i j =
      other p d U i j + a j * other p d U i s + b j * other p d U i r :=
    other_sum _ _ _ _ _ _ _ _ _
  have hbit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hb : TurnBasis g p k W := by
    intro j
    constructor
    · intro f
      unfold W
      simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum,(h j).1 f,
        (h s).1 f,(h r).1 f,mul_zero,add_zero]
    intro i
    by_cases hir : i = r
    · subst i
      rw [turn_flip kr]
      change other p d W r j = _
      rw [corr,he']
      rcases hbit (other p d U r r) with h0|h1
      · simp only [h0,a,if_true,mul_one,mul_zero,add_zero]
        rw [other,(h j).2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      · simp only [a,b,h1,one_ne_zero,if_false,zero_mul,add_zero,mul_one]
        rw [other,(h j).2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    by_cases his : i = s
    · subst i
      rcases hbit (other p d U r r) with h0|h1
      · rw [turn_flip (d := d) (show k s = d s + 1 by simp [k,h0])]
        change other p d W s j = _
        rw [corr,he,mul_one]
        simp only [b,h0,if_true]
        rw [other,(h j).2,add_assoc (if s = j then (1 : ZMod 2) else 0) (marks p s (U j)),
          add_assoc,CharTwo.add_self_eq_zero,add_zero]
      · have ks : k s = d s := by simp [k,hir,h1]
        have hk : turn p k s (W j) = turn p d s (W j) := by simp [turn,ks]
        rw [hk]
        unfold W
        rw [turn_sum,(h r).2,if_neg hir,(h j).2]
        simp [a,h1]
    have hk : turn p k i (W j) = turn p d i (W j) := by simp [turn,hstay i his hir]
    rw [hk]
    unfold W
    rw [turn_sum,(h s).2,(h r).2,(h j).2]
    simp [his,hir]
  have hs (j : V) (hj : s ≠ j) : other p k W s j =
      marks p r (U j) + if other p d U r r = 0 then 0 else other p d U s j := by
    rcases hbit (other p d U r r) with h0|h1
    · rw [other,turn_flip (d := d) (show k s = d s + 1 by simp [k,h0]),add_assoc,
        CharTwo.add_self_eq_zero,add_zero]
      unfold W
      rw [turn_sum,(h j).2,(h s).2,(h r).2]
      simp [hr.1,hj,a,h0]
    have ks : k s = d s := by simp [k,hr.1,h1]
    have hk : other p k W s j = other p d W s j := by simp [other,turn,ks]
    rw [hk,corr,he]
    simp [a,b,h1,add_comm]
  refine ⟨k,W,hb,⟨hr.1,?_⟩,?_,?_⟩
  · rw [hs r hr.1,he]
    have hx : other p d U r r = 1 + marks p r (U r) := by simp [other,(h r).2]
    rw [hx]
    exact (show ∀ z : ZMod 2, z + (if 1 + z = 0 then 0 else 1) = 1 by decide) _
  · intro v hvs hn hm
    have hz : other p d U s v = 0 :=
      (hbit _).resolve_right (fun h => hn ⟨hvs.symm,h⟩)
    have ht := hm.2
    rw [other,(h v).2,if_neg hm.1,zero_add] at ht
    exact ⟨hvs.symm,by rw [hs v hvs.symm,ht,hz,ite_self,add_zero]⟩
  intro u v hus hur hsu hru huv
  have h₁ : other p d U u s = 0 :=
    (hbit _).resolve_right (fun he => hsu (h.contact_symm hp ⟨hus,he⟩))
  have h₂ : other p d U u r = 0 :=
    (hbit _).resolve_right (fun he => hru (h.contact_symm hp ⟨hur,he⟩))
  have hk : other p k W u v = other p d W u v := by simp [other,turn,hstay u hus hur]
  exact ⟨huv.1,by rw [hk,corr,h₁,h₂,mul_zero,mul_zero,add_zero,add_zero,huv.2]⟩

#print axioms TurnBasis.change
end
end RailBridge.Turns

/-!
# Two specified contacts with the root

A change at the last edge shortens a shortest path to a root neighbor.
To reach two targets, first make them neighbors of each other.
The same argument can keep the contact until the root touches the two targets.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}

private theorem reach_one (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (P : (V → ZMod 2) → (V → E → ZMod 2) → Prop) (s a : V) (ha : a ≠ s)
    (h₀ : ∃ d U, TurnBasis g p d U ∧ P d U)
    (hkeep : ∀ d U k W r, TurnBasis g p d U → P d U → contact p d U s r →
      TurnBasis g p k W → contact p k W s r →
      (∀ v, v ≠ s → ¬ contact p d U s v → contact p d U r v → contact p k W s v) →
      (∀ u v, u ≠ s → u ≠ r → ¬ contact p d U s u → ¬ contact p d U r u →
        contact p d U u v → contact p k W u v) → P k W) :
    ∃ d U, TurnBasis g p d U ∧ P d U ∧ contact p d U s a := by
  classical
  by_contra! bad
  have avoid (n : ℕ) : ∀ d U, TurnBasis g p d U → P d U →
      ∀ z : ℕ → V, z 0 = a → (∀ i < n, contact p d U (z i) (z (i+1))) →
      z n ≠ s ∧ ¬ contact p d U s (z n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d U h hP z hz he
      cases n with
      | zero => rw [hz]; exact ⟨ha,bad d U h hP⟩
      | succ n =>
        have hprev (i : ℕ) (hi : i ≤ n) := ih i (by omega) d U h hP z hz
          (fun j hj => he j (by omega))
        have hlast := h.contact_symm hp (he n (by omega))
        constructor
        · intro heq
          rw [heq] at hlast
          exact (hprev n le_rfl).2 hlast
        intro hr
        let r := z (n+1)
        let S := (range (n+1)).filter fun i => contact p d U r (z i)
        have hS : S.Nonempty := ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),hlast⟩⟩
        let j := S.min' hS
        obtain ⟨hj,hj'⟩ := mem_filter.mp (S.min'_mem hS)
        have hjn : j < n+1 := mem_range.mp hj
        obtain ⟨k,W,hk,hs,hn,hf⟩ := h.change hp hr
        have hpk := hkeep d U k W r h hP hr hk hs hn hf
        have hz' (i : ℕ) (hi : i < j) : contact p k W (z i) (z (i+1)) := by
          have hv := hprev i (by omega)
          refine hf _ _ hv.1 ?_ hv.2 ?_ (he i (by omega))
          · intro hi'
            exact hv.2 (hi'.symm ▸ (show contact p d U s r from hr))
          · intro hu
            exact Nat.not_le.mpr hi (S.min'_le i
              (mem_filter.mpr ⟨mem_range.mpr (by omega),hu⟩))
        have hv := hprev j (by omega)
        exact (ih j hjn k W hk hpk z hz hz').2 (hn _ hv.1 hv.2 hj')
  obtain ⟨d,U,h,hP⟩ := h₀
  let R (v : V) := ∃ n : ℕ, ∃ z : ℕ → V, z 0 = a ∧
    (∀ i < n, contact p d U (z i) (z (i+1))) ∧ z n = v
  have step (v w : V) (hv : R v) (hw : contact p d U v w) : R w := by
    obtain ⟨n,z,hz,he,rfl⟩ := hv
    refine ⟨n+1,fun i => if i = n+1 then w else z i,by simp [hz],?_,by simp⟩
    intro i hi
    by_cases h' : i = n
    · subst i
      simpa
    simpa [show i ≠ n+1 by omega,h'] using he i (by omega)
  have hc := h.contact_connected hg hl hp (fun v => decide (R v))
    (fun v w hvw => by
      have he : R v ↔ R w := ⟨fun h => step _ _ h hvw,fun hw => step _ _ hw (h.contact_symm hp hvw)⟩
      simp [he]) a s
  have hr : R a := ⟨0,fun _ => a,rfl,fun _ hi => by omega,rfl⟩
  have hs : R s := of_decide_eq_true (hc.symm.trans (decide_eq_true hr))
  obtain ⟨n,z,hz,he,hs⟩ := hs
  exact (avoid n d U h hP z hz he).1 hs

theorem one_contact (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    {s a : V} (ha : a ≠ s) : ∃ d U, TurnBasis g p d U ∧ contact p d U s a := by
  obtain ⟨d,U,h⟩ := exists_turn_basis hg hl hp s
  obtain ⟨k,W,hk,_,ha'⟩ := reach_one hg hl hp (fun _ _ => True) s a ha
    ⟨d,U,h,trivial⟩ (by intros; trivial)
  exact ⟨k,W,hk,ha'⟩

/-- One allowed basis puts the two specified vertices in contact with the root. -/
theorem two_contacts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    {s a b : V} (ha : a ≠ s) (hb : b ≠ s) :
    ∃ d U, TurnBasis g p d U ∧ contact p d U s a ∧ contact p d U s b := by
  by_cases he : b = a
  · subst b
    obtain ⟨d,U,h,ha'⟩ := one_contact hg hl hp ha
    exact ⟨d,U,h,ha',ha'⟩
  obtain ⟨d,U,h,hab⟩ := one_contact hg hl hp he
  by_contra! hn
  have avoid {k W} (hw : TurnBasis g p k W) (hx : contact p k W a b) :
      ¬ contact p k W s a ∧ ¬ contact p k W s b := by
    constructor
    · intro ha'
      obtain ⟨l,Z,hz,hsa,hf,_⟩ := hw.change hp ha'
      exact hn l Z hz hsa (hf _ hb (hn _ _ hw ha') hx)
    intro hb'
    obtain ⟨l,Z,hz,hsb,hf,_⟩ := hw.change hp hb'
    exact hn l Z hz (hf _ ha (fun h => hn _ _ hw h hb') (hw.contact_symm hp hx)) hsb
  have hkeep : ∀ k W, TurnBasis g p k W → contact p k W a b → ¬ contact p k W s a :=
    fun _ _ hw hx => (avoid hw hx).1
  apply absurd (reach_one hg hl hp (fun k W => contact p k W a b) s a ha ⟨d,U,h,hab⟩ ?_)
  · rintro ⟨k,W,hw,hx,hsa⟩
    exact hkeep k W hw hx hsa
  intro k W l Z r hw hx hr hz _ hf hu
  obtain ⟨ha',hb'⟩ := avoid hw hx
  by_cases hra : contact p k W r a
  · have hbr : b ≠ r := by rintro rfl; contradiction
    have hrb : ¬ contact p k W r b := fun hrb =>
      hn l Z hz (hf _ ha ha' hra) (hf _ hb hb' hrb)
    exact hz.contact_symm hp (hu b a hb hbr hb' hrb (hw.contact_symm hp hx))
  have har : a ≠ r := by rintro rfl; contradiction
  exact hu a b ha har ha' hra hx

#print axioms two_contacts
end
end RailBridge.Turns
