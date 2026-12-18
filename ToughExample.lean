import ToughGraph
import DirectedTriples
import TourCertificate
import RankObstruction

/-!
# A sharp example on the graph with 42 vertices

Each vertex supplies the triple with its two successors.
After deletion of each vertex, two distance tables give paths to and from
one other vertex. These paths imply the sparsity condition on each strict subset.
-/

namespace ToughGraph
open Finset FractionalCuts SelectedCutTours TSPRealTours TourCertificate CutObjectives
noncomputable section

private def f : City → City := ![
  7, 2, 1, 4, 3, 6, 5, 10, 0, 15, 11, 12, 16, 14, 13, 40, 23, 18, 29, 21, 36,
  22, 41, 17, 8, 24, 25, 28, 32, 27, 31, 26, 20, 39, 30, 33, 35, 38, 9, 34, 37, 19]

private def g : City → City := ![
  1, 3, 41, 2, 5, 7, 40, 6, 16, 8, 9, 13, 4, 11, 15, 14, 17, 19, 30, 20, 12,
  23, 21, 22, 36, 31, 27, 26, 0, 28, 29, 25, 24, 32, 35, 34, 37, 39, 10, 33, 38, 18]

private def fi : City → City := ![
  8, 2, 1, 4, 3, 6, 5, 0, 24, 38, 7, 10, 11, 14, 13, 9, 12, 23, 17, 41, 32,
  19, 21, 16, 25, 26, 31, 29, 27, 18, 34, 30, 28, 35, 39, 36, 20, 40, 37, 33, 15, 22]

private def gi : City → City := ![
  28, 0, 3, 1, 12, 4, 7, 5, 9, 10, 38, 13, 20, 11, 15, 14, 8, 16, 41, 17, 19,
  22, 23, 21, 32, 31, 27, 26, 29, 30, 18, 25, 33, 39, 35, 34, 24, 36, 40, 37, 6, 2]

private def root (r : City) : City := if r = 0 then 1 else 0

/-- Row `r` omits vertex `r`. The rightmost digit gives the distance for vertex zero. -/
private def digit (rows : List ℕ) (r v : City) : ℕ :=
  (rows.getD r.val 0 >>> (4 * v.val)) % 16

private def back (r v : City) : ℕ :=
  digit ([
    0x7887898976a98789ba889569788764569979832100,
    0x445345544343212332556673455676732145566500,
    0x445345544343212332556673455676732145567080,
    0x445345544343212332556673455676732145560560,
    0x445345544343212332556673455676732145506560,
    0x445345544343212332556673455676732145076560,
    0x445345544343212332556673455676732140566560,
    0x445345544343212332556673455676732105676560,
    0x475966546843212357556773458986789098976560,
    0x475966544343212332556773458986780198976560,
    0x445345544343212332556673455676702165676560,
    0x445345544343212332556673455676032145566560,
    0x445345544343212332556673455670832145566560,
    0x445345544343212332556673455606732145566560,
    0x445345544343212332556673455086732145566560,
    0x445345544343212332556673450986732145566560,
    0x445345544343212332556673405677832145566560,
    0x445345544343212332656673075677832145566560,
    0x84534554434321233299a670895677832145567980,
    0x445345544343212332556603455676732145566560,
    0x445345544343212332556073455676732145566560,
    0x445345544343212332550673455676732145566560,
    0x445345544343212332506673455676732145566560,
    0x445345544343212332056673455676732145566560,
    0x445345546743212350556673455676732145566560,
    0x445345544343212302556673455676732145566560,
    0x445345544343212032556673455676732145566560,
    0x445345544343210432556673455676732145566560,
    0x745345564345605432889676785677832145567880,
    0x745345564345012332889676785677832145567880,
    0x445345564340212332556673455676732145566560,
    0x445345544303212332556673455676732145566560,
    0x445345546043212332556673455676732145566560,
    0x445345540343212332556673455676732145566560,
    0x445345504343212332556673455676732145566560,
    0x445345044343212332556673455676732145566560,
    0x445340544343212332556773455676732145566560,
    0x445306544343212332556773455676732145566560,
    0x475066544343212332556773458986732146566560,
    0x440345544343212332556673455676732145566560,
    0x40534554434321233255667345a986732146566560,
    0x045345544343212332576673455676732145567980] : List ℕ) r v

private def forth (r v : City) : ℕ :=
  digit ([
    0x257665677654455667554433667875656744321100,
    0x835449766787899998678877654544323412356700,
    0x835449766787899998678877654544323412332010,
    0x335446766765566778665544654544323412350210,
    0x335446766765566778665544654544323412302210,
    0x335446766765566778665544654544323412032210,
    0x357666788765566778665544654544323410432210,
    0x368776788765566778665544779aa6988905432210,
    0x335446766765566778665544654544323012332210,
    0x335446766765566778665544656544320912332210,
    0x335446766765566778665544776786905612332210,
    0x335446766765566778665544654566023412332210,
    0x335446766765566778665544654540323412332210,
    0x335446766765566778665544654504323412332210,
    0x335446766765566778665544654044323412332210,
    0x335446766765566778665544650544323412332210,
    0x335446766765566778665544704544323412332210,
    0x335446766765566778665544054544323412332210,
    0x335446766787899998665540654544323412332210,
    0x335449766765566778678804654544323412332210,
    0x335449766765566778665044654544323412332210,
    0x335446766765566778670544654544323412332210,
    0x335446766765566778605544654544323412332210,
    0x335446766765566778065544654544323412332210,
    0x335446766765566770665544654544323412332210,
    0x335446766765566708665544654544323412332210,
    0x335446766765566078665544654544323412332210,
    0x335446766765560778665544654544323412332210,
    0x335446766765506778665544654544323412332210,
    0x335446766765098778665544654544323412332210,
    0x335446766790566788665544654544323412332210,
    0x335446766705566788665544654544323412332210,
    0x335446766065566778665544654544323412332210,
    0x335446760765566778665544654544323412332210,
    0x335446706765566778665544654544323412332210,
    0x335446066765566778665544654544323412332210,
    0x335440766765566778665544654544323412332210,
    0x339406788765566778665544654544323412332210,
    0x335046766765566778665544654544323412332210,
    0x330446788765566778665544654544323412332210,
    0x308876788765566778665544654544323412332210,
    0x035449766787899998678877654544323412332210] : List ℕ) r v

private theorem keys (i : City) : i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i ∧
    f (fi i) = i ∧ g (gi i) = i ∧ fi (f i) = i ∧ gi (g i) = i := by
  revert i
  decide

set_option maxHeartbeats 2000000 in
private theorem descent (r i : City) (hr : i ≠ r) (hi : i ≠ root r) :
    ((f i ≠ r ∧ back r (f i) < back r i) ∨ (g i ≠ r ∧ back r (g i) < back r i)) ∧
    ((fi i ≠ r ∧ forth r (fi i) < forth r i) ∨ (gi i ≠ r ∧ forth r (gi i) < forth r i)) := by
  revert r i
  decide

private theorem counts (v : City) :
    (univ.filter fun i => f i = v).card + (univ.filter fun i => g i = v).card = 2 := by
  have hf : ∀ i, f i = v ↔ i = fi v := by
    intro i
    constructor
    · intro h
      exact (keys i).2.2.2.2.2.1.symm.trans (congrArg fi h)
    rintro rfl
    exact (keys v).2.2.2.1
  have hg : ∀ i, g i = v ↔ i = gi v := by
    intro i
    constructor
    · intro h
      exact (keys i).2.2.2.2.2.2.symm.trans (congrArg gi h)
    rintro rfl
    exact (keys v).2.2.2.2.1
  have hf' : (univ.filter fun i => f i = v) = {fi v} := by ext i; simp [hf]
  have hg' : (univ.filter fun i => g i = v) = {gi v} := by ext i; simp [hg]
  rw [hf',hg',card_singleton,card_singleton]

private theorem expand (r : City) (S : Finset City)
    (hs : S.Nonempty) (ht : S ⊂ univ.erase r) :
    ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r) := by
  by_cases h : root r ∈ S
  · let A := univ.erase r \ S
    have hne : A.Nonempty := sdiff_nonempty.mpr ht.2
    obtain ⟨v,hv,hmin⟩ := A.exists_min_image (forth r) hne
    have hv' := mem_sdiff.mp hv
    have hroot : v ≠ root r := fun he => hv'.2 (he.symm ▸ h)
    have hprev (u) (hu : u ≠ r) (hd : forth r u < forth r v) : u ∈ S := by
      by_contra hn
      exact (not_le.mpr hd) (hmin u (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu,mem_univ _⟩,hn⟩))
    have hvr := (mem_erase.mp hv'.1).1
    rcases (descent r v hvr hroot).2 with ⟨he,hd⟩ | ⟨he,hd⟩
    · exact ⟨fi v,hprev _ he hd,Or.inl (by rw [(keys v).2.2.2.1]; exact ⟨hv'.2,hvr⟩)⟩
    exact ⟨gi v,hprev _ he hd,Or.inr (by rw [(keys v).2.2.2.2.1]; exact ⟨hv'.2,hvr⟩)⟩
  obtain ⟨v,hv,hmin⟩ := S.exists_min_image (back r) hs
  have hroot : v ≠ root r := fun he => h (he ▸ hv)
  have hvr := (mem_erase.mp (ht.1 hv)).1
  refine ⟨v,hv,?_⟩
  rcases (descent r v hvr hroot).1 with ⟨he,hd⟩ | ⟨he,hd⟩
  · exact Or.inl ⟨fun hx => (not_le.mpr hd) (hmin _ hx),he⟩
  exact Or.inr ⟨fun hx => (not_le.mpr hd) (hmin _ hx),he⟩

private def tours : Fin 3 → List City := ![
  [16, 23, 17, 19, 18, 41, 22, 21, 20, 24, 8, 15, 13, 14, 40, 6, 5, 4, 3, 2, 1,
   7, 10, 9, 11, 12, 36, 37, 38, 39, 33, 35, 34, 30, 29, 31, 25, 27, 26, 28, 32],
  [7, 6, 5, 40, 37, 38, 10, 11, 13, 14, 15, 9, 8, 16, 12, 4, 2, 3, 1, 41, 21,
   23, 22, 17, 18, 19, 20, 36, 35, 34, 33, 39, 32, 24, 25, 26, 31, 30, 29, 27, 28],
  [1, 2, 41, 19, 21, 22, 23, 17, 16, 4, 3, 5, 7, 6, 10, 9, 38, 40, 15, 14, 11,
   13, 12, 20, 32, 33, 34, 39, 37, 35, 30, 18, 29, 28, 27, 26, 25, 31, 24, 36, 8]]

private theorem valid (i : Fin 3) : IsTour (0 : City) (tours i) := by
  unfold IsTour
  revert i
  decide

private def edge (e : City × City) : City × City :=
  if e.1 ≤ e.2 then e else (e.2,e.1)

private def triples (i : City) := [(i,f i),(i,g i),(f i,g i)]

private def legs (i : Fin 3) := arcs (0 : City) (tours i) 0

private theorem match_edges :
    ((List.ofFn triples).flatten.map edge).Perm ((List.ofFn legs).flatten.map edge) := by
  decide

private theorem same_cost (c : City → City → ℝ) (hc : ∀ i j, c i j = c j i) :
    ∑ i, (c i (f i) + c i (g i) + c (f i) (g i)) =
      ∑ i, pathCost c 0 (tours i) 0 := by
  let w := fun e : City × City => c e.1 e.2
  have he : w ∘ edge = w := by
    funext ⟨i,j⟩
    by_cases hij : i ≤ j <;> simp [w,edge,hij,hc j i]
  have h := (match_edges.map w).sum_eq
  simp only [List.map_map,he,List.map_flatten,List.sum_flatten,List.map_ofFn,
    List.sum_ofFn,Function.comp_apply] at h
  simp only [RankObstruction.pathCost_eq_sum_arcs]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  simp [triples,w,add_assoc]

/-- The minimum has a witness that is the mean of three Hamiltonian tours. -/
theorem sharp_tour_mixture :
    ∃ U : City → City → City → ℝ, TripleWeights U ∧
      objective (fun i j => (missing i j : ℝ)) (used U) = 14 / 3 ∧
      used U ∈ convexHull ℝ (TourHull.points (0 : City)) := by
  have hd (i : City) : i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i :=
    ⟨(keys i).1,(keys i).2.1,(keys i).2.2.1⟩
  have hu := directed_triples_weights f g hd counts expand
  refine ⟨directedTriples f g,hu,?_,?_⟩
  · rw [directed_triples_objective f g hd counts expand _
      (fun i j => by rw [missing_symm i j])]
    have htotal : ∑ i, (missing i (f i) + missing i (g i) + missing (f i) (g i)) = 14 := by
      decide
    have h := congrArg (Nat.cast : ℕ → ℝ) htotal
    push_cast at h
    rw [h]
    ring
  refine mem_convexHull_of_scaled_tours (show 3 ≤ Fintype.card City by decide)
    0 3 (by decide) (fun _ => 1) tours valid (by decide) ?_
  intro u v
  rw [← objective_edge_value hu.symmetric,
    directed_triples_objective f g hd counts expand _ (edgeInd_symm u v),
    same_cost _ (edgeInd_symm u v)]
  simp only [Nat.cast_ofNat,Nat.cast_one,one_mul,tourEdge]
  ring

theorem sharp_outside :
    IsLeast {x : ℝ | ∃ U : City → City → City → ℝ, TripleWeights U ∧
        objective (fun i j => (missing i j : ℝ)) (used U) = x} (14 / 3) := by
  obtain ⟨U,hu,hcost,-⟩ := sharp_tour_mixture
  refine ⟨⟨U,hu,hcost⟩,?_⟩
  rintro x ⟨W,hw,rfl⟩
  exact outside_weight hw

#print axioms sharp_tour_mixture
#print axioms sharp_outside

end
end ToughGraph
