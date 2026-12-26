import SixTreePorts
import ShoreJoin

/-!
# A constant list through arbitrary path substitutions

An internal edge is in three initial sets and one parity correction.
The parent specifies six masks at the four ports. Each child can
permute its own list before the six rows are joined.
-/

namespace CutParityLaw.Six

open Finset RailBridge PathPair
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V}

/-- Connect the shore before repair. After repair the odd ports must agree
with the specified masks in their given order. -/
def Accepts (g : E → V × V) (a : Fin 4 → V) (p : Pattern) (f : Fin 4 → Bool) : Prop :=
  ∃ (r : Row → Pattern) (H J : Row → E → ℕ),
    (∀ x j, parity (r x) j = mask (parity p j) (f j) x) ∧
    (∀ d, Loads (fun x => H x d) (fun x => J x d)) ∧
    (∀ x, Connected g (univ.filter fun d => 0 < H x d)) ∧
    ∀ x, Fills g a (r x) (H x + J x)

/-- Permit both orientations of a pair. Only division two can be unavailable. -/
def Flexible (g : E → V × V) (a : Fin 4 → V) : Prop :=
  ∀ p : Pattern, p.1 < 3 → ∀ f : Fin 4 → Bool, (∑ j, bit (f j)) = 0 →
    (turn p f ≠ 1 → p.1 ≠ 2) → Accepts g a p f

theorem singleton (p : Pattern) (f : Fin 4 → Bool) (hf : (∑ j, bit (f j)) = 0) :
    Accepts (fun e : Empty => e.elim : Empty → Unit × Unit) (fun _ => ()) p f := by
  obtain ⟨r,hr⟩ := patterns p f hf
  refine ⟨r,0,0,hr,fun d => d.elim,?_,?_⟩
  · intro _ _ _ i j
    rw [Subsingleton.elim i j]
  intro x
  constructor
  · intro _ _ i j
    rw [Subsingleton.elim i j]
  intro z
  simpa only [crossing,Fintype.sum_empty,zero_add,Function.comp_def] using pins_constant (r x) (z ())

theorem Accepts.reorder {p d : Pattern} {f : Fin 4 → Bool} (h : Accepts g a d f)
    (σ : Equiv.Perm Row) (w : Bool) (hw : ∀ x, side (σ x) = (side x ^^ w : Bool))
    (hs : ∀ x j,
      mask (parity d j) (f j) (σ x) = mask (parity p j) (f j) x) : Accepts g a p f := by
  obtain ⟨r,H,J,hr,hL,hH,hJ⟩ := h
  refine ⟨r ∘ σ,H ∘ σ,J ∘ σ,fun x j => (hr _ _).trans (hs x j),?_,
    fun x => hH (σ x),fun x => hJ (σ x)⟩
  intro e
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hL e
  refine ⟨fun x => h₁ (σ x),(Equiv.sum_comp σ (fun x => H x e)).trans h₂,
    (Equiv.sum_comp σ (fun x => J x e)).trans h₃,?_⟩
  intro s
  have h : ∀ u v w : Bool, ((u ^^ w : Bool) = (v ^^ w : Bool)) ↔ u = v := by decide
  have he := (Equiv.sum_comp σ
    (fun x => if side x = (s ^^ w : Bool) then H x e + J x e else 0)).trans (h₄ (s ^^ w))
  simpa only [hw,h,Function.comp_apply] using he

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {U D : I → Type} [∀ i, Fintype (D i)]
    {c : ∀ i, Fin 4 → U i} {G : ∀ i, D i → U i × U i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

omit [DecidableEq I] [DecidableEq B] in
private theorem splice (hu : Function.Bijective (pinList u e))
    {p : Pattern} {f : Fin 4 → Bool} (r : Row → Pattern) (t : Row → I → Pattern)
    (hr : ∀ x j, parity (r x) j = mask (parity p j) (f j) x)
    (Y Z : ∀ i, Row → D i → ℕ) (H J : Row → B → ℕ)
    (hY : ∀ i d, Loads (fun x => Y i x d) (fun x => Z i x d))
    (hH : ∀ b, Loads (fun x => H x b) (fun x => J x b))
    (hy : ∀ i x, Connected (G i) (univ.filter fun d => 0 < Y i x d))
    (hc : ∀ x, Connected (lower e) (univ.filter fun b => 0 < H x b))
    (hf : ∀ i x, Fills (G i) (c i) (t x i) (Y i x + Z i x))
    (hp : ∀ x j, parity (t x (u j).1) (u j).2 = parity (r x) j)
    (hb : ∀ x b, (parity (t x (e b).1.1) (e b).1.2).toNat = (H x b + J x b) % 2 ∧
       (parity (t x (e b).2.1) (e b).2.2).toNat = (H x b + J x b) % 2) :
    Accepts (join G c e) (locate c ∘ u) p f := by
  refine ⟨r,fun x => copies (fun i => Y i x) (H x),fun x => copies (fun i => Z i x) (J x),
    hr,?_,fun x => join_connected (fun i => hy i x) (hc x),?_⟩
  · rintro (⟨i,d⟩|b)
    · exact hY i d
    exact hH b
  intro x
  have hconn : Connected (lower e) (univ.filter fun b => 0 < (H x + J x) b) := by
    apply connected_mono (hc x)
    intro b h
    exact mem_filter.mpr ⟨mem_univ _,Nat.add_pos_left (mem_filter.mp h).2 _⟩
  have heq : copies (fun i => Y i x) (H x) + copies (fun i => Z i x) (J x) =
      copies (fun i => Y i x + Z i x) (H x + J x) := by
    ext (⟨i,d⟩|b) <;> rfl
  rw [heq]
  obtain ⟨hs,ht⟩ := join_walk (fun i => hf i x) hconn (fun z => pins (r x) (z ∘ u))
    (pin_balance hu _ _ _ (hp x) (hb x))
  exact ⟨hs,ht⟩

omit [Fintype I] [DecidableEq I] in
/-- Complete the two paths to six connected sets with the specified local parities. -/
theorem path_connection (P : PathPair u e) (F : Finset B)
    (v : I → Fin 4 → Bool) (hb : ∀ b, v (e b).1.1 (e b).1.2 = decide (b ∈ F) ∧
      v (e b).2.1 (e b).2.2 = decide (b ∈ F)) :
    ∃ H J : Row → B → ℕ, (∀ b, Loads (fun x => H x b) (fun x => J x b)) ∧
      (∀ x, Connected (lower e) (univ.filter fun b => 0 < H x b)) ∧
      ∀ x b, (mask (parity (P.child (e b).1.1) (e b).1.2) (v (e b).1.1 (e b).1.2) x).toNat =
        (H x b + J x b) % 2 ∧
        (mask (parity (P.child (e b).2.1) (e b).2.2) (v (e b).2.1 (e b).2.2) x).toNat =
        (H x b + J x b) % 2 := by
  obtain ⟨T,hT,hcount⟩ := connect P.connected P.other F
  let k (x : Row) (b : B) := mask (decide (b ∈ P.edges)) (decide (b ∈ F)) x
  let H (x : Row) (b : B) := (T x b).toNat
  let J (x : Row) (b : B) := (T x b ^^ k x b).toNat
  refine ⟨H,J,hcount,?_,?_⟩
  · intro x
    have h : ∀ b : Bool, 0 < b.toNat ↔ b = true := by decide
    simpa only [H,h] using hT x
  intro x b
  have hb' {s : Bool} (h : s = true ↔ b ∈ P.edges) : s = decide (b ∈ P.edges) :=
    Bool.eq_iff_iff.mpr (by simpa using h)
  rw [(hb b).1,(hb b).2,hb' (P.ends b).1,hb' (P.ends b).2]
  have hm : (k x b).toNat = (H x b + J x b) % 2 := by
    unfold H J
    cases T x b <;> cases k x b <;> decide
  exact ⟨hm,hm⟩

/-- A single decomposition suffices when the parent uses its division.
The repeated mask can have any even size. -/
theorem attach (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (hn : 2 ≤ Fintype.card I) (hs : ∀ i, Flexible (G i) (c i))
    (f : Fin 4 → Bool) (hf : (∑ j, bit (f j)) = 0) :
    Accepts (join G c e) (locate c ∘ u) A.root f := by
  obtain ⟨P,_,z,hp,hz,_,hz'⟩ := A.compatible hu hn (turn A.root f)
  rw [← hp] at hz ⊢
  obtain ⟨F,v,he,ht,hv,hb⟩ := P.mix hu f hf z hz
  obtain ⟨r,hr⟩ := patterns P.root f hf
  choose t Y Z hτ hY hy hfill using fun i => hs i (P.child i) (P.pairs i) (v i) (he i)
    (by rw [ht]; exact hz' i)
  obtain ⟨H,J,hcount,hconn,hm⟩ := path_connection P F v hb
  refine splice hu r (fun x i => t i x) hr Y Z H J hY hcount hy hconn hfill ?_ ?_
  · intro x j
    rw [hτ,hr,P.pins,hv]
  intro x b
  rw [hτ,hτ]
  exact hm x b

/-- The same six rows work at every depth. Two root divisions suffice.
The child orders are arbitrary. -/
theorem substitute (A B' : PathPair u e) (ha : A.root.1 = 0) (hb : B'.root.1 = 1)
    (hu : Function.Bijective (pinList u e)) (hn : 2 ≤ Fintype.card I)
    (hs : ∀ i, Flexible (G i) (c i)) : Flexible (join G c e) (locate c ∘ u) := by
  intro p hp f hf ht
  obtain ⟨d,hd,σ,w,hw,hσ⟩ := align hp ha hb hf ht
  apply Accepts.reorder _ σ w hw hσ
  rcases hd with rfl|rfl
  · exact attach A hu hn hs f hf
  exact attach B' hu hn hs f hf

#print axioms attach
#print axioms substitute

end
end CutParityLaw.Six
