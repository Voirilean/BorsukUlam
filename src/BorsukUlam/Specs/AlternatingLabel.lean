import BorsukUlam.Specs.CubeTriangulation

namespace Specs.AlternatingLabel

open Specs.CubeTriangulation

/-- A labeling `lam : ℤ^{k+1} → ℤ` is odd and non-zero on the grid sphere `S_m^k`. -/
def IsOddLabel (m k : ℕ) (lam : (Fin (k + 1) → ℤ) → ℤ) : Prop :=
  ∀ v : Fin (k + 1) → ℤ, onGridSphere m v → lam v ≠ 0 ∧ lam (-v) = -lam v

/-- A labeling has no complementary edge on `S_m^k`: any two grid-sphere points at
`ℓ_∞`-distance at most `1` cannot carry opposite labels. -/
def NoComplementaryEdge (m k : ℕ) (lam : (Fin (k + 1) → ℤ) → ℤ) : Prop :=
  ∀ u v : Fin (k + 1) → ℤ,
    onGridSphere m u → onGridSphere m v →
    (∀ i : Fin (k + 1), (u i - v i).natAbs ≤ 1) →
    lam u ≠ -lam v

/-- A finite set of integers `S` is alternating of dimension `r` with leading sign `sgn ∈ {1, -1}`
if `S = {sgn * a_0, -sgn * a_1, ..., sgn * (-1)^r * a_r}` for some strictly increasing
sequence of positive natural numbers `0 < a_0 < a_1 < ... < a_r`. -/
def IsAltWithSign (sgn : ℤ) (r : ℕ) (S : Finset ℤ) : Prop :=
  ∃ a : Fin (r + 1) → ℕ, StrictMono a ∧ (∀ i : Fin (r + 1), 0 < a i) ∧
    S = Finset.univ.image (fun i : Fin (r + 1) => sgn * ((-1 : ℤ) ^ (i : ℕ)) * (a i : ℤ))

/-- Positive alternating label set of dimension `r` (`+a_0, -a_1, +a_2, ...`). -/
def IsPosAlt (r : ℕ) (S : Finset ℤ) : Prop :=
  IsAltWithSign 1 r S

/-- Negative alternating label set of dimension `r` (`-a_0, +a_1, -a_2, ...`). -/
def IsNegAlt (r : ℕ) (S : Finset ℤ) : Prop :=
  IsAltWithSign (-1) r S

open Classical in
/-- All positive alternating `k`-simplices on the `k`-dimensional grid sphere `S_m^k`. -/
noncomputable def posAltSimplices (m k : ℕ) (lam : (Fin (k + 1) → ℤ) → ℤ) :
    Finset (Finset (Fin (k + 1) → ℤ)) :=
  (sphereSimplices m k k).filter (fun σ => IsPosAlt k (σ.image lam))

open Classical in
/-- All positive alternating `k`-simplices on the upper hemisphere `H_+^k`. -/
noncomputable def upperPosAltSimplices (m k : ℕ) (lam : (Fin (k + 1) → ℤ) → ℤ) :
    Finset (Finset (Fin (k + 1) → ℤ)) :=
  (upperHemiSimplices m k k).filter (fun σ => IsPosAlt k (σ.image lam))

open Classical in
/-- All negative alternating `k`-simplices on the upper hemisphere `H_+^k`. -/
noncomputable def upperNegAltSimplices (m k : ℕ) (lam : (Fin (k + 1) → ℤ) → ℤ) :
    Finset (Finset (Fin (k + 1) → ℤ)) :=
  (upperHemiSimplices m k k).filter (fun σ => IsNegAlt k (σ.image lam))

open Classical in
/-- All positive alternating `k`-simplices on the lower hemisphere `H_-^k`. -/
noncomputable def lowerPosAltSimplices (m k : ℕ) (lam : (Fin (k + 1) → ℤ) → ℤ) :
    Finset (Finset (Fin (k + 1) → ℤ)) :=
  (lowerHemiSimplices m k k).filter (fun σ => IsPosAlt k (σ.image lam))

open Classical in
/-- All positive alternating `k`-simplices on the equator `E^{k+1} ⊂ S_m^{k+1}`. -/
noncomputable def equatorPosAltFacets (m k : ℕ) (lam : (Fin (k + 2) → ℤ) → ℤ) :
    Finset (Finset (Fin (k + 2) → ℤ)) :=
  (equatorSimplices m (k + 1) k).filter (fun τ => IsPosAlt k (τ.image lam))

open Classical in
/-- Vertices `w ∈ σ` whose deletion leaves a positive alternating `k`-facet. -/
noncomputable def posAltFacets {α : Type*} [DecidableEq α] (k : ℕ) (lam : α → ℤ)
    (σ : Finset α) : Finset α :=
  σ.filter (fun w => IsPosAlt k ((σ.erase w).image lam))

end Specs.AlternatingLabel
