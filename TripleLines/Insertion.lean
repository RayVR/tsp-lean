import TripleLines.Passage
import TripleLines.Tours
import BranchRows.Base

/-!
# Four spare edges after insertion of a complete bipartite graph on six cities
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

section

open Branch

def across (i : Fin 3) : Hub × Hub := ((false,i),(true,i))

/-- The long path goes from left 0 through right 1, left 2, right 2,
left 1 to right 0. The other paths join the ends of 1 and 2. -/
def shortPair (e : Cell) :=
  decide (e = (1,1) ∨ e = (0,0) ∨ e = (2,0) ∨ e = (0,2))

def shortPin (i : Fin 3) := decide (i ≠ 0)

theorem path_degree (b : Bool) (f : Hub → ℕ) :
    (∑ e ∈ color shortPair b, (f (corners e).1 + f (corners e).2)) +
      (∑ i ∈ color shortPin b, (f (across i).1 + f (across i).2)) = 2 * ∑ w, f w := by
  cases b <;> simp [shortPin,shortPair,corners,across,color,sum_filter,Fintype.sum_prod_type,
    Fintype.sum_bool,Fin.sum_univ_three] <;> omega

theorem path_labels {Y : Type} (b : Bool) (f : Hub → Y) (he : Flat corners (color shortPair b) f) :
    (∀ i ∈ color shortPin b, f (across i).1 = f (across i).2) ∧
    (∀ w, ∃ i ∈ color shortPin b, f w = f (across i).1) := by
  cases b
  · have h01 := he (0,1) (by decide)
    have h21 := he (2,1) (by decide)
    have h22 := he (2,2) (by decide)
    have h12 := he (1,2) (by decide)
    have h10 := he (1,0) (by decide)
    simp only [corners] at h01 h21 h22 h12 h10
    have hh (w : Hub) : f w = f (false,0) := by
      rcases w with ⟨u,i⟩
      cases u <;> fin_cases i <;> simp_all
    exact ⟨fun i _ => (hh _).trans (hh _).symm,fun w => ⟨0,by decide,hh w⟩⟩
  have h11 := he (1,1) (by decide)
  have h00 := he (0,0) (by decide)
  have h20 := he (2,0) (by decide)
  have h02 := he (0,2) (by decide)
  simp only [corners] at h11 h00 h20 h02
  have h22 := h20.trans (h00.symm.trans h02)
  constructor
  · intro i hi
    fin_cases i
    · contradiction
    · exact h11
    · exact h22
  rintro ⟨u,i⟩
  fin_cases i
  · exact ⟨2,by decide,by cases u <;> simp_all [across]⟩
  · exact ⟨1,by decide,by cases u <;> simp [across,h11]⟩
  · exact ⟨2,by decide,by cases u <;> simp [across,h22]⟩

theorem diagonal_bound {Y : Type} [DecidableEq Y] (f : Hub → Y) :
    (changes across f).card ≤ (changes corners f).card := by
  apply card_le_card_of_injOn (fun i => (i,i))
  · intro i hi
    exact (show (i,i) ∈ changes corners f by simpa [changes,across,corners] using hi)
  intro i _ j _ h
  exact congrArg Prod.fst h

#print axioms path_degree
#print axioms path_labels
#print axioms diagonal_bound

end

/-! ## Choose the single path in each of three different rows -/

section

open Branch

theorem pick_order (t : Fin 3 → Bool) (h : PathSubtour.Nonconstant t) :
    ∃ (π : Equiv.Perm (Fin 3)) (z : Bool), ∀ i, t (π i) = (shortPin i ^^ z) := by
  obtain ⟨π,hπ⟩ : ∃ π : Equiv.Perm (Fin 3), t (π 1) = t (π 2) := by
    have hp : ∀ x y z : Bool, y = z ∨ x = z ∨ x = y := by decide
    rcases hp (t 0) (t 1) (t 2) with h|h|h
    · exact ⟨Equiv.refl _,h⟩
    · exact ⟨Equiv.swap 0 1,by rwa [Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]⟩
    exact ⟨Equiv.swap 0 2,by rw [Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h.symm⟩
  have hn : t (π 0) ≠ t (π 2) := by
    intro he
    have hconst (i) : t i = t (π 2) := by
      obtain ⟨j,rfl⟩ := π.surjective i
      fin_cases j <;> simp [he,hπ]
    obtain ⟨i,j,hij⟩ := h
    exact hij ((hconst i).trans (hconst j).symm)
  have hb : t (π 2) = (true ^^ t (π 0)) :=
    (by decide : ∀ x y : Bool, x ≠ y → y = (true ^^ x)) _ _ hn
  refine ⟨π,t (π 0),?_⟩
  intro i
  fin_cases i <;> simp [shortPin,hπ,hb]

def pairMap (π : Equiv.Perm (Fin 3)) := Equiv.prodCongr π π
def hubMap (π : Equiv.Perm (Fin 3)) := Equiv.prodCongr (Equiv.refl Bool) π

def pathRow (π : Equiv.Perm (Fin 3)) (z : Bool) (e : Cell) :=
  shortPair ((pairMap π).symm e) ^^ z

private theorem xor_choice (x z b : Bool) : (x ^^ z) = b ↔ x = (b ^^ z) := by
  revert x z b
  decide

private theorem travel {A : Type} [Fintype A] {x y : A → Bool}
    (π : Equiv.Perm A) (z b : Bool) (h : ∀ i, x (π i) = (y i ^^ z)) (f : A → ℕ) :
    (∑ i ∈ color x b, f i) = ∑ i ∈ color y (b ^^ z), f (π i) := by
  rw [color,color,sum_filter,sum_filter,← Equiv.sum_comp π]
  exact sum_congr rfl fun i _ => by simp only [h,xor_choice]

private theorem travel_mem {A : Type} [Fintype A] {x y : A → Bool}
    (π : Equiv.Perm A) (z b : Bool) (h : ∀ i, x (π i) = (y i ^^ z)) (i) :
    π i ∈ color x b ↔ i ∈ color y (b ^^ z) := by
  simp [color,h,xor_choice]

theorem path_passage {s : Fin 3 → Fin 3 → Bool} (hs : ∀ j, PathSubtour.Nonconstant (s j)) :
    ∃ r, Passage corners across s r := by
  choose π z ho using fun j => pick_order _ (hs j)
  let r (j) := pathRow (π j) (z j)
  have hp (j e) : r j (pairMap (π j) e) = (shortPair e ^^ z j) := by
    simp [r,pathRow]
  refine ⟨r,⟨?_,?_,diagonal_bound⟩⟩
  · intro j b f
    rw [travel _ _ _ (hp j),travel _ _ _ (ho j),← Equiv.sum_comp (hubMap (π j)) f]
    exact path_degree (b ^^ z j) (f ∘ hubMap (π j))
  intro Y j b f hf
  have hh : Flat corners (color shortPair (b ^^ z j)) (f ∘ hubMap (π j)) :=
    fun e he => hf (pairMap (π j) e) ((travel_mem _ _ _ (hp j) e).mpr he)
  obtain ⟨h₁,h₂⟩ := path_labels _ _ hh
  constructor
  · intro i hi
    obtain ⟨u,rfl⟩ := (π j).surjective i
    exact h₁ u ((travel_mem _ _ _ (ho j) u).mp hi)
  intro w
  obtain ⟨u,rfl⟩ := (hubMap (π j)).surjective w
  obtain ⟨i,hi,he⟩ := h₂ u
  exact ⟨π j i,(travel_mem _ _ _ (ho j) i).mpr hi,he⟩

#print axioms path_passage

end

/-! ## Four spare edges after substitution on three edges -/

section

open Branch TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [Fintype E]
    {g : E ⊕ Fin 3 → V × V} {p : Fin 3 → E ⊕ Fin 3 → Bool} {k : E ⊕ Fin 3 → Fin 4}

omit [Fintype E] in
theorem three_colors (hk : Function.Injective (fun i => k (.inr i))) (j : Fin 3) :
    PathSubtour.Nonconstant (ports (cut k) j) := by
  have h : ∀ a b c : Fin 4, ∀ i : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c →
      pattern i.succ a ≠ pattern i.succ b ∨ pattern i.succ a ≠ pattern i.succ c := by
    decide
  rcases h (k (.inr 0)) (k (.inr 1)) (k (.inr 2)) j
      ⟨hk.ne (by decide),hk.ne (by decide),hk.ne (by decide)⟩ with hh|hh
  · exact ⟨0,1,hh⟩
  exact ⟨0,2,hh⟩

/-- Replace three edges by a copy of K₃,₃. The links on each side
inherit the three previous choices, so either triple permits another insertion. -/
theorem SixRows.insert_three (ht : SixRows g p)
    (hm : ∀ j, PathSubtour.Nonconstant (ports p j)) :
    ∃ r, SixRows (PairRank.extend g corners across) (extendRows p r) ∧
      Passage corners across (ports p) r := by
  obtain ⟨r,hr⟩ := path_passage hm
  exact ⟨r,ht.extend hr,hr⟩

omit [Fintype E] in
theorem links_mixed (hm : ∀ j, PathSubtour.Nonconstant (ports p j))
    (r : Fin 3 → Cell → Bool) (b : Bool) (j : Fin 3) :
    PathSubtour.Nonconstant (fun i => extendRows p r j (.inr (.inl (i,b)))) := hm j

variable [DecidableEq V] [DecidableEq E]

theorem Reserve.insert_three (ht : Reserve g k) (hg : Quartic g) (hp : Proper g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hk : Function.Injective (fun i => k (.inr i))) :
    SubtourFeasible (graphPoint 4 (extend g corners across)) ∧
    ∃ r, SixRows (PairRank.extend g corners across) (extendRows (cut k) r) := by
  obtain ⟨r,hr,hq⟩ := (ht.rows hg hp).insert_three (three_colors hk)
  refine ⟨hr.feasible (extend_loopless hl ?_ across) (hq.regular (hg.regular hl)),r,hr⟩
  intro e
  simp [corners]

omit [DecidableEq E] in
theorem inserted_twelve (ht : SixRows g p)
    (hm : ∀ j, PathSubtour.Nonconstant (ports p j)) (x : V ⊕ Hub)
    (Z : Finset (E ⊕ Fin 3 × Bool ⊕ Cell)) (hz : Z.card ≤ 4) :
    ∃ L : Fin 2 × Fin 3 × Bool → List (V ⊕ Hub), (∀ i, IsTour x (L i)) ∧
      ∀ c : (V ⊕ Hub) → (V ⊕ Hub) → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c x (L i) x) / 12 ≤
        4 / 3 * objective c (graphPoint 4 (extend g corners across)) -
        (∑ e ∈ Z, c (extend g corners across e).1 (extend g corners across e).2) / 6 := by
  classical
  letI : Nontrivial (V ⊕ Hub) := ⟨.inr (false,0),.inr (true,0),by simp⟩
  obtain ⟨r,hr,_⟩ := ht.insert_three hm
  exact hr.twelve x Z hz

#print axioms three_colors
#print axioms SixRows.insert_three
#print axioms Reserve.insert_three
#print axioms inserted_twelve

end

end
end RailBridge.PairRank
