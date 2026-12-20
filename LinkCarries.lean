import LinkCut
import LinkRelabel

/-!
# Parity sums and responses for equivalent graphs

An equivalence of vertices and edges keeps the parity sum of a shore.
It also keeps each color response on the image of the edge sets.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F}

omit [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
private lemma carries_add {u : V ≃ W} {d : E ≃ F} (he : Carries g h u d)
    (f : W → ZMod 2) (e : E) :
    f (h (d e)).1 + f (h (d e)).2 = f (u (g e).1) + f (u (g e).2) := by
  rcases he e with hh | hh
  · rw [hh]
  · rw [hh]
    exact add_comm _ _

omit [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
private lemma carries_connected {u : V ≃ W} {d : E ≃ F} (he : Carries g h u d)
    {X : Finset E} {Y : Finset F} (hx : Connected g X) (hxy : ∀ e ∈ X, d e ∈ Y) :
    Connected h Y := by
  intro f hf
  have hc : ∀ v₁ v₂ : V, f (u v₁) = f (u v₂) :=
    hx (f ∘ u) fun e heX => by
      have hfd := hf (d e) (hxy e heX)
      rcases he e with hh | hh <;> rw [hh] at hfd
      · exact hfd
      · exact hfd.symm
  intro w₁ w₂
  obtain ⟨v₁, rfl⟩ := u.surjective w₁
  obtain ⟨v₂, rfl⟩ := u.surjective w₂
  exact hc v₁ v₂

omit [DecidableEq E] [DecidableEq F] in
theorem Carries.total {u : V ≃ W} {d : E ≃ F} (he : Carries g h u d)
    (ht : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = ∑ p, f (a p))
    (f : W → ZMod 2) :
    (∑ e, (f (h e).1 + f (h e).2)) = ∑ p, f ((u ∘ a) p) := by
  rw [← Equiv.sum_comp d (fun e => f (h e).1 + f (h e).2)]
  simp_rw [carries_add he f]
  exact ht (f ∘ u)

omit [DecidableEq E] [DecidableEq F] in
theorem Carries.even {u : V ≃ W} {d : E ≃ F} (he : Carries g h u d)
    (ht : EvenState g univ) : EvenState h univ := by
  intro f
  rw [← Equiv.sum_comp d (fun e => f (h e).1 + f (h e).2)]
  simp_rw [carries_add he f]
  exact ht (f ∘ u)

theorem Carries.response {u : V ≃ W} {d : E ≃ F} (he : Carries g h u d)
    {c : Bool → V} {t : Bool} {S H : Finset E} (hr : Response g c t S H) :
    Response h (u ∘ c) t (S.map d.toEmbedding) (H.map d.toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · refine carries_connected he hr.red fun e heX => ?_
    rcases mem_union.mp heX with heS | heH
    · exact mem_union_left _ (mem_map_of_mem d.toEmbedding heS)
    · exact mem_union_right _ (mem_map_of_mem d.toEmbedding heH)
  · refine carries_connected he hr.blue fun e heX => ?_
    rcases mem_union.mp heX with heS | heH
    · refine mem_union_left _ (mem_compl.mpr fun hm => ?_)
      rcases mem_map.mp hm with ⟨e', he', hde⟩
      exact mem_compl.mp heS (d.injective hde ▸ he')
    · exact mem_union_right _ (mem_map_of_mem d.toEmbedding heH)
  · intro f
    rw [Finset.sum_map]
    simp only [Equiv.toEmbedding_apply, carries_add he f]
    exact hr.parity (f ∘ u)

#print axioms Carries.total
#print axioms Carries.response
#print axioms Carries.even

end RailBridge.TwoPort

/-!
# Shore rules for equivalent graphs

An equivalence of vertices and edges keeps `FourPort` and `Flexible` on the image ports.
A permutation of `Port` then moves the two rules to `b`.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F}

private lemma ends_comp (u : V → W) (i : Fin 3) :
    ends (u ∘ a) i = u ∘ ends a i := by
  funext b
  cases b <;> simp [ends]

private lemma carries_four_port {u : V ≃ W} {d : E ≃ F}
    (he : Carries g h u d) (hf : FourPort g a univ) :
    FourPort h (u ∘ a) univ := by
  refine ⟨he.total hf.total, fun w hw => ?_⟩
  obtain ⟨S, H, hresp, hprice⟩ := hf.price (w ∘ d) fun e => hw (d e)
  refine ⟨fun i => (S i).map d.toEmbedding, fun i => (H i).map d.toEmbedding, fun i => ?_, ?_⟩
  · rw [ends_comp]
    exact he.response (hresp i)
  · simp only [Finset.sum_map, Equiv.toEmbedding_apply]
    rw [← Equiv.sum_comp d w]
    exact hprice

private lemma carries_flexible {u : V ≃ W} {d : E ≃ F}
    (he : Carries g h u d) (hj : Flexible g a univ) :
    Flexible h (u ∘ a) univ := by
  refine ⟨he.total hj.total, fun w hw k => ?_⟩
  obtain ⟨i, S, H, T, J, hik, hodd, heven, hprice⟩ := hj.price (w ∘ d) (fun e => hw (d e)) k
  refine ⟨i, S.map d.toEmbedding, H.map d.toEmbedding,
    T.map d.toEmbedding, J.map d.toEmbedding, hik, ?_, ?_, ?_⟩
  · rw [ends_comp]
    exact he.response hodd
  · rw [ends_comp]
    exact he.response heven
  · simp only [Finset.sum_map, Equiv.toEmbedding_apply]
    rw [← Equiv.sum_comp d w]
    exact hprice

/-- Equivalent graphs have the same two rules for the same ports. -/
theorem Carries.rules {u : V ≃ W} {d : E ≃ F} {π : Equiv.Perm Port}
    (he : Carries g h u d) (ha : ∀ p, u (a p) = b (π p))
    (hf : FourPort g a univ) (hj : Flexible g a univ) :
    FourPort h b univ ∧ Flexible h b univ := by
  have hb : (u ∘ a) ∘ π.symm = b := by
    funext p
    simp [ha]
  exact ⟨hb ▸ (carries_four_port he hf).relabel π.symm,
    hb ▸ (carries_flexible he hj).relabel π.symm⟩

#print axioms Carries.rules

end RailBridge.TwoPort
