import BlockCovers.Ports

/-!
# Local choices on an induced subgraph

Each exit contributes one incidence at its endpoint inside the shore.
The internal incidences and the exits together restore degree four.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank

section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S T : Finset V}

def sockets (q : Hub ≃ ↥(border g S)) (w : Hub) : ↥S :=
  ⟨pin g S (q w).val,pin_mem (q w).property⟩

/-- The block can choose at least eight distinct repair edges
for each request at its six ports. -/
def Available (g : E → V × V) (S : Finset V) : Prop :=
  ∃ (q : Hub ≃ ↥(border g S)) (k m : ℕ) (T : Fin m → Fin 3 → ↥(inside g S)),
    8 ≤ k ∧ Choices (paidGraph g S) (sockets q) k T

omit [Fintype V] [DecidableEq E] in
theorem degree (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (q : Hub ≃ ↥(border g S)) (v : ↥S) :
    incidences (paidGraph g S) (sockets q) (fun _ => true) (fun _ => true) true v = 4 := by
  have hu {α : Type} [Fintype α] : color (fun _ : α => true) true = univ := by simp [color]
  simp only [incidences,hu,paidGraph,sockets,Subtype.ext_iff]
  rw [Equiv.sum_comp q (fun e : ↥(border g S) => if pin g S e.val = v.val then 1 else 0),
    sum_coe_sort (inside g S) (fun e => (if (g e).1 = v.val then 1 else 0) +
      if (g e).2 = v.val then 1 else 0),
    sum_coe_sort (border g S) (fun e => if pin g S e = v.val then 1 else 0),
    ← hg.degree v.val,Paired.star,card_filter,inside,border,
    sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h₁ : (g e).1 = v.val
  · have h₂ := hl e
    rw [h₁] at h₂
    by_cases h : (g e).2 ∈ S <;> simp [pin,h₁,h₂.symm,v.property,h]
  by_cases h₂ : (g e).2 = v.val
  · by_cases h : (g e).1 ∈ S <;> simp [pin,h₁,h₂,v.property,h]
  by_cases h : (g e).1 ∈ S <;> simp [pin,h₁,h₂,h]

#print axioms degree

end

variable {V E B : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype B] {g : E → V × V} {S : B → Finset V}

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem endpoints (hg : Quartic g)
    (hc : ∀ e, ∃ i, (g e).1 ∈ S i ∨ (g e).2 ∈ S i)
    (q : ∀ i, Hub ≃ ↥(border g (S i))) (a : B × Hub ≃ Link g S × Bool)
    (ha : ∀ v, port S q (a.symm v) = foot S hg v) :
    let G := junctions a (fun i => paidGraph g (S i)) (fun i => sockets (q i))
    ∀ e, Prod.map (city S) (city S) (G e) = g (edge S hg e) ∨
      Prod.map (city S) (city S) (G e) = (g (edge S hg e)).swap := by
  intro G
  rintro ((⟨i,e⟩|e)|⟨⟨v,t⟩,b⟩)
  · exact Or.inl rfl
  · have h₁ := congrArg Prod.snd (ha (.inl e,false))
    have h₂ := congrArg Prod.snd (ha (.inl e,true))
    exact Or.inl (Prod.ext h₁ h₂)
  let e := newLink S hg ((v,t),b)
  have h : (city S (G (.inr ((v,t),b))).1,city S (G (.inr ((v,t),b))).2) =
      (tip g v.val e,v.val) := by
    cases b
    · exact Prod.ext (congrArg Prod.snd (ha (.inr (v,t),false))) rfl
    exact Prod.ext (congrArg Prod.snd (ha (.inr (v,t),true))) rfl
  have he : e ∈ star g v.val := (turns S hg v (t,b)).property
  rcases (at_outer hc he).2 with hh|hh
  · exact Or.inr (h.trans (congrArg Prod.swap hh.symm))
  exact Or.inl (h.trans hh.symm)

#print axioms endpoints

end
end RailBridge.SixBlock.Cover
