import TourHull
import CutObjectives

/-!
# A subtour point on nine cities

The integer edge table is three times row 15 in the nine-city table of
Cook, Hougardy and Petrich (doi:10.60507/FK2/JK95PC, version 3).
-/

namespace NineTurns

def weight : Fin 9 → Fin 9 → ℕ :=
  ![![0, 0, 0, 2, 0, 3, 0, 1, 0],
    ![0, 0, 2, 0, 3, 0, 0, 0, 1],
    ![0, 2, 0, 1, 0, 0, 0, 3, 0],
    ![2, 0, 1, 0, 0, 0, 0, 0, 3],
    ![0, 3, 0, 0, 0, 0, 2, 1, 0],
    ![3, 0, 0, 0, 0, 0, 2, 0, 1],
    ![0, 0, 0, 0, 2, 2, 0, 1, 1],
    ![1, 0, 3, 0, 1, 0, 1, 0, 0],
    ![0, 1, 0, 3, 0, 1, 1, 0, 0]]

def distance : Fin 9 → Fin 9 → ℕ :=
  ![![0, 4, 2, 2, 3, 1, 3, 3, 3],
    ![4, 0, 2, 4, 1, 3, 3, 3, 3],
    ![2, 2, 0, 2, 3, 3, 3, 1, 3],
    ![2, 4, 2, 0, 3, 3, 3, 3, 1],
    ![3, 1, 3, 3, 0, 4, 2, 2, 4],
    ![1, 3, 3, 3, 4, 0, 2, 4, 2],
    ![3, 3, 3, 3, 2, 2, 0, 2, 2],
    ![3, 3, 1, 3, 2, 4, 2, 0, 4],
    ![3, 3, 3, 1, 4, 2, 2, 4, 0]]

noncomputable def x (a b : Fin 9) : ℝ := weight a b / (3 : ℝ)

noncomputable def cost (a b : Fin 9) : ℝ := distance a b

end NineTurns
