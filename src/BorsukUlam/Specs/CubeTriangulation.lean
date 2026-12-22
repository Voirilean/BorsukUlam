import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

namespace Specs.CubeTriangulation

/-- A grid point in `ℤ^d` lies in the discrete cube `[-m, m]^d`. -/
def inGridCube (m : ℕ) {d : ℕ} (v : Fin d → ℤ) : Prop :=
  ∀ i : Fin d, (v i).natAbs ≤ m

/-- A grid point in `ℤ^d` lies on the boundary of `[-m, m]^d`, i.e. `max_i |v_i| = m`. -/
def onGridSphere (m : ℕ) {d : ℕ} (v : Fin d → ℤ) : Prop :=
  inGridCube m v ∧ ∃ i : Fin d, (v i).natAbs = m

/-- The upper hemisphere of the `k`-dimensional grid sphere `S_m^k ⊂ ℤ^{k+1}` (`v_k ≥ 0`). -/
def inUpperHemi (m k : ℕ) (v : Fin (k + 1) → ℤ) : Prop :=
  onGridSphere m v ∧ 0 ≤ v (Fin.last k)

/-- The lower hemisphere of the `k`-dimensional grid sphere `S_m^k ⊂ ℤ^{k+1}` (`v_k ≤ 0`). -/
def inLowerHemi (m k : ℕ) (v : Fin (k + 1) → ℤ) : Prop :=
  onGridSphere m v ∧ v (Fin.last k) ≤ 0

/-- The equator of the `k`-dimensional grid sphere `S_m^k ⊂ ℤ^{k+1}` (`v_k = 0`). -/
def onEquator (m k : ℕ) (v : Fin (k + 1) → ℤ) : Prop :=
  onGridSphere m v ∧ v (Fin.last k) = 0

/-- A finite set of grid points in `ℤ^d` forms a simplex in the centrally symmetric
(reflected) Kuhn triangulation iff:
1. all vertices lie in a common closed orthant (`0 ≤ u_i * v_i`),
2. their coordinatewise absolute values form a chain, and
3. every coordinate differs by at most `1` across the simplex. -/
def IsReflectedKuhn {d : ℕ} (σ : Finset (Fin d → ℤ)) : Prop :=
  (∀ u ∈ σ, ∀ v ∈ σ, ∀ i : Fin d, 0 ≤ u i * v i) ∧
  (∀ u ∈ σ, ∀ v ∈ σ,
    (∀ i : Fin d, (u i).natAbs ≤ (v i).natAbs) ∨
    (∀ i : Fin d, (v i).natAbs ≤ (u i).natAbs)) ∧
  (∀ u ∈ σ, ∀ v ∈ σ, ∀ i : Fin d, (u i - v i).natAbs ≤ 1)

/-- The finite set of all integer lattice points in `[-m, m]^d`. -/
def gridCubeFinset (m d : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))

open Classical in
/-- All `r`-simplices (cardinality `r + 1`) of the reflected Kuhn triangulation
whose vertices satisfy `P` and lie in `[-m, m]^{k+1}`. -/
noncomputable def kuhnSimplices (m k r : ℕ) (P : (Fin (k + 1) → ℤ) → Prop) :
    Finset (Finset (Fin (k + 1) → ℤ)) :=
  ((gridCubeFinset m (k + 1)).powersetCard (r + 1)).filter
    (fun σ => (∀ v ∈ σ, P v) ∧ IsReflectedKuhn σ)

/-- All `r`-simplices on the `k`-dimensional grid sphere `S_m^k`. -/
noncomputable def sphereSimplices (m k r : ℕ) : Finset (Finset (Fin (k + 1) → ℤ)) :=
  kuhnSimplices m k r (onGridSphere m)

/-- All `r`-simplices on the upper hemisphere `H_+^k ⊂ S_m^k`. -/
noncomputable def upperHemiSimplices (m k r : ℕ) : Finset (Finset (Fin (k + 1) → ℤ)) :=
  kuhnSimplices m k r (inUpperHemi m k)

/-- All `r`-simplices on the lower hemisphere `H_-^k ⊂ S_m^k`. -/
noncomputable def lowerHemiSimplices (m k r : ℕ) : Finset (Finset (Fin (k + 1) → ℤ)) :=
  kuhnSimplices m k r (inLowerHemi m k)

/-- All `r`-simplices on the equator `E^k ⊂ S_m^k`. -/
noncomputable def equatorSimplices (m k r : ℕ) : Finset (Finset (Fin (k + 1) → ℤ)) :=
  kuhnSimplices m k r (onEquator m k)

open Classical in
/-- All `(k + 1)`-simplices in the upper hemisphere `H_+^{k+1}` containing the `k`-simplex `τ`. -/
noncomputable def upperCofacets (m k : ℕ) (τ : Finset (Fin (k + 2) → ℤ)) :
    Finset (Finset (Fin (k + 2) → ℤ)) :=
  (upperHemiSimplices m (k + 1) (k + 1)).filter (fun σ => τ ⊆ σ)

/-- Canonical embedding of `ℤ^{k+1}` into the equator `v_{k+1} = 0` of `ℤ^{k+2}`. -/
def liftEquator {k : ℕ} (v : Fin (k + 1) → ℤ) : Fin (k + 2) → ℤ :=
  Fin.snoc v 0

end Specs.CubeTriangulation
