import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Specs.BorsukUlam

/-- The `n`-dimensional unit sphere `S^n` in the Euclidean space `ℝ^{n+1}`,
defined as the set of vectors with Euclidean norm `1`. -/
abbrev UnitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- A vector in `ℝ^{n+1}` lies on `UnitSphere n` iff its Euclidean norm equals `1`. -/
theorem mem_unitSphere_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ UnitSphere n ↔ ‖x‖ = 1 :=
  mem_sphere_zero_iff_norm

/-- A vector in `ℝ^{n+1}` lies on `UnitSphere n` iff the sum of squares of its coordinates is `1`. -/
theorem mem_unitSphere_iff_sum_sq {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ UnitSphere n ↔ ∑ i : Fin (n + 1), (x i) ^ 2 = 1 := by
  rw [mem_unitSphere_iff, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hnn : 0 ≤ ∑ i : Fin (n + 1), (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  constructor
  · intro h
    have hsq := congrArg (fun r : ℝ => r ^ 2) h
    simpa [Real.sq_sqrt hnn] using hsq
  · intro h
    rw [h, Real.sqrt_one]

/-- A canonical basepoint `(1, 0, ..., 0)` on `UnitSphere n`. -/
def basePoint (n : ℕ) : UnitSphere n :=
  ⟨(WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (fun i => if i = 0 then (1 : ℝ) else 0), by
    rw [mem_unitSphere_iff_sum_sq]
    change ∑ i : Fin (n + 1), (if i = 0 then (1 : ℝ) else 0) ^ 2 = 1
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ 0) h⟩

/-- The `n`-dimensional unit sphere `S^n` is nonempty for every `n : ℕ`. -/
theorem unitSphere_nonempty (n : ℕ) : (UnitSphere n).Nonempty :=
  ⟨(basePoint n).1, (basePoint n).2⟩

/-- The antipodal map `x ↦ -x` on the `n`-dimensional unit sphere `S^n`. -/
def antipodal {n : ℕ} (x : UnitSphere n) : UnitSphere n :=
  ⟨-x.1, by
    rw [mem_unitSphere_iff, norm_neg, ← mem_unitSphere_iff]
    exact x.2⟩

@[simp]
theorem coe_antipodal {n : ℕ} (x : UnitSphere n) :
    (antipodal x : EuclideanSpace ℝ (Fin (n + 1))) = -(x : EuclideanSpace ℝ (Fin (n + 1))) :=
  rfl

/-- Applying the antipodal map twice returns the original point. -/
@[simp]
theorem antipodal_antipodal {n : ℕ} (x : UnitSphere n) :
    antipodal (antipodal x) = x :=
  Subtype.ext (neg_neg x.1)

/-- No point on `UnitSphere n` equals its own antipodal point. -/
theorem antipodal_ne_self {n : ℕ} (x : UnitSphere n) :
    antipodal x ≠ x := by
  intro h
  have hval : -x.1 = x.1 := congrArg Subtype.val h
  have hzero : x.1 = 0 := by
    have h2 : (2 : ℝ) • x.1 = 0 := by
      rw [two_smul]
      calc x.1 + x.1 = -x.1 + x.1 := by rw [hval]
        _ = 0 := by simp
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hnorm : ‖x.1‖ = 1 := mem_unitSphere_iff.mp x.2
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The antipodal map on `UnitSphere n` is continuous. -/
theorem continuous_antipodal (n : ℕ) : Continuous (antipodal (n := n)) :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk _

/-- A function `g : S^n → ℝ^m` is odd if `g (-x) = -g x` for all `x ∈ S^n`. -/
def IsOdd {n m : ℕ} (g : UnitSphere n → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ x : UnitSphere n, g (antipodal x) = -g x

/-- A map `g : S^n → S^m` is antipode-preserving if `g (-x) = -g x` for all `x ∈ S^n`. -/
def IsAntipodePreserving {n m : ℕ} (g : UnitSphere n → UnitSphere m) : Prop :=
  ∀ x : UnitSphere n, g (antipodal x) = antipodal (g x)

/-- **Borsuk–Ulam Theorem**:
For every non-negative integer `n` and every continuous function `f : S^n → ℝ^n`,
there exists a point `x ∈ S^n` such that `f x = f (-x)`. -/
def BorsukUlamStatement : Prop :=
  ∀ (n : ℕ) (f : UnitSphere n → EuclideanSpace ℝ (Fin n)),
    Continuous f → ∃ x : UnitSphere n, f x = f (antipodal x)

end Specs.BorsukUlam
