import BorsukUlam.Specs.BorsukUlam
import BorsukUlam.Specs.AlternatingLabel

namespace Impl.Topology.DiscreteReduction

open Specs.BorsukUlam
open Specs.CubeTriangulation
open Specs.AlternatingLabel

section Helpers

open Classical

/-- The `ℓ_∞` unit sphere in `Fin (n + 1) → ℝ`. -/
abbrev InfSphere (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  Metric.sphere (0 : Fin (n + 1) → ℝ) 1

private theorem infSphere_nonempty (n : ℕ) : (InfSphere n).Nonempty := by
  refine ⟨fun _ => (1 : ℝ), ?_⟩
  rw [mem_sphere_zero_iff_norm, Pi.norm_def]
  simp [Finset.sup_const Finset.univ_nonempty]

/-- Linear homeomorphism from `Fin (n + 1) → ℝ` to `EuclideanSpace ℝ (Fin (n + 1))`. -/
private noncomputable def toEuclid (n : ℕ) (x : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm x

private theorem continuous_toEuclid (n : ℕ) : Continuous (toEuclid n) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous

private theorem toEuclid_neg (n : ℕ) (x : Fin (n + 1) → ℝ) :
    toEuclid n (-x) = -toEuclid n x :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.map_neg x

private theorem toEuclid_ne_zero {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ InfSphere n) :
    toEuclid n x ≠ 0 := by
  intro h0
  have hx0 : x = 0 := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.map_eq_zero_iff.mp h0
  rw [mem_sphere_zero_iff_norm, hx0, norm_zero] at hx
  exact zero_ne_one hx

/-- Radial projection from the `ℓ_∞` unit sphere to the Euclidean unit sphere `UnitSphere n`. -/
private noncomputable def radialProj {n : ℕ} (x : InfSphere n) : UnitSphere n :=
  ⟨(‖toEuclid n x.1‖)⁻¹ • toEuclid n x.1, by
    rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (toEuclid_ne_zero x.2))⟩

private theorem continuous_radialProj (n : ℕ) : Continuous (radialProj (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.smul ?_ ((continuous_toEuclid n).comp continuous_subtype_val)
  refine Continuous.inv₀ (continuous_norm.comp ((continuous_toEuclid n).comp continuous_subtype_val)) ?_
  intro x
  exact norm_ne_zero_iff.mpr (toEuclid_ne_zero x.2)

/-- Antipodal map on `InfSphere n`. -/
private def negInf {n : ℕ} (x : InfSphere n) : InfSphere n :=
  ⟨-x.1, by simp [mem_sphere_zero_iff_norm, norm_neg]⟩

private theorem radialProj_neg {n : ℕ} (x : InfSphere n) :
    radialProj (negInf x) = antipodal (radialProj x) := by
  apply Subtype.ext
  change (‖toEuclid n (-x.1)‖)⁻¹ • toEuclid n (-x.1) =
    -((‖toEuclid n x.1‖)⁻¹ • toEuclid n x.1)
  rw [toEuclid_neg, norm_neg, smul_neg]

/-- Set of coordinates achieving the maximum absolute value of `y : Fin n → ℝ`. -/
private noncomputable def maxAbsSet (n : ℕ) (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∀ j : Fin n, |y j| ≤ |y i|)

private theorem maxAbsSet_nonempty {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    (maxAbsSet n y).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |y i|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j => hi j (Finset.mem_univ j)⟩⟩

private theorem maxAbsSet_neg (n : ℕ) (y : Fin n → ℝ) :
    maxAbsSet n (-y) = maxAbsSet n y := by
  ext i
  simp [maxAbsSet, abs_neg]

/-- Least coordinate `i : Fin n` maximizing `|y i|`. -/
private noncomputable def pickMaxIdx (n : ℕ) (hn : 0 < n) (y : Fin n → ℝ) : Fin n :=
  (maxAbsSet n y).min' (maxAbsSet_nonempty hn y)

private theorem pickMaxIdx_neg (n : ℕ) (hn : 0 < n) (y : Fin n → ℝ) :
    pickMaxIdx n hn (-y) = pickMaxIdx n hn y := by
  apply le_antisymm
  · apply Finset.min'_le
    rw [maxAbsSet_neg]
    exact Finset.min'_mem _ (maxAbsSet_nonempty hn y)
  · apply Finset.min'_le
    rw [← maxAbsSet_neg]
    exact Finset.min'_mem _ (maxAbsSet_nonempty hn (-y))

private theorem pickMaxIdx_is_max {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (j : Fin n) :
    |y j| ≤ |y (pickMaxIdx n hn y)| :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (maxAbsSet_nonempty hn y))).2 j

private theorem norm_eq_abs_pickMaxIdx {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    ‖y‖ = |y (pickMaxIdx n hn y)| := by
  apply le_antisymm
  · rw [Pi.norm_def]
    have hle : (Finset.univ.sup fun i : Fin n => ‖y i‖₊) ≤ ‖y (pickMaxIdx n hn y)‖₊ := by
      apply Finset.sup_le
      intro j _
      exact_mod_cast pickMaxIdx_is_max hn y j
    exact_mod_cast hle
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm y (pickMaxIdx n hn y)

/-- Assign `±(i₀ + 1)` where `i₀` is the least coordinate maximizing `|y i|`
and the sign is the sign of `y i₀` (taking `-` when `y i₀ ≤ 0`). -/
private noncomputable def coordSignLabel (n : ℕ) (hn : 0 < n) (y : Fin n → ℝ) : ℤ :=
  let i₀ := pickMaxIdx n hn y
  if 0 < y i₀ then ((i₀ : ℕ) : ℤ) + 1 else -(((i₀ : ℕ) : ℤ) + 1)

private theorem coordSignLabel_ne_zero {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    coordSignLabel n hn y ≠ 0 := by
  unfold coordSignLabel
  dsimp only
  split_ifs <;> omega

private theorem coordSignLabel_natAbs {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    (coordSignLabel n hn y).natAbs = (pickMaxIdx n hn y : ℕ) + 1 := by
  unfold coordSignLabel
  dsimp only
  split_ifs <;> omega

private theorem coordSignLabel_natAbs_le {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    (coordSignLabel n hn y).natAbs ≤ n := by
  rw [coordSignLabel_natAbs]
  exact (pickMaxIdx n hn y).isLt

private theorem coordSignLabel_neg {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0) :
    coordSignLabel n hn (-y) = -coordSignLabel n hn y := by
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have habs_pos : 0 < |y (pickMaxIdx n hn y)| := by
    rwa [← norm_eq_abs_pickMaxIdx hn y]
  have hne : y (pickMaxIdx n hn y) ≠ 0 := abs_pos.mp habs_pos
  unfold coordSignLabel
  dsimp only
  rw [pickMaxIdx_neg n hn y]
  simp only [Pi.neg_apply]
  by_cases hpos : 0 < y (pickMaxIdx n hn y)
  · have hneg : ¬ (0 < -y (pickMaxIdx n hn y)) := by linarith
    simp [hpos, hneg]
  · have hlt : y (pickMaxIdx n hn y) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    have hneg : 0 < -y (pickMaxIdx n hn y) := by linarith
    simp [hpos, hneg]

/-- Rescale an integer grid point `v` by `1 / m`. -/
private noncomputable def gridToReal (m : ℕ) {d : ℕ} (v : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (v i : ℝ) / (m : ℝ)

private theorem gridToReal_neg (m : ℕ) {d : ℕ} (v : Fin d → ℤ) :
    gridToReal m (-v) = -gridToReal m v := by
  ext i
  simp [gridToReal, neg_div]

private theorem gridToReal_mem_infSphere {m n : ℕ} (hm : 1 ≤ m) {v : Fin (n + 1) → ℤ}
    (hv : onGridSphere m v) :
    gridToReal m v ∈ InfSphere n := by
  rw [mem_sphere_zero_iff_norm, Pi.norm_def]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hcube, i₀, hi₀⟩ := hv
  have hle : ∀ i : Fin (n + 1), ‖gridToReal m v i‖₊ ≤ 1 := by
    intro i
    change |(v i : ℝ) / (m : ℝ)| ≤ 1
    rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos]
    have hnat : (v i).natAbs ≤ m := hcube i
    have habs : |(v i : ℝ)| = ((v i).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact_mod_cast hnat
  have heq : ‖gridToReal m v i₀‖₊ = 1 := by
    apply Subtype.ext
    change |(v i₀ : ℝ) / (m : ℝ)| = 1
    rw [abs_div, abs_of_pos hm_pos, div_eq_one_iff_eq hm_pos.ne']
    have habs : |(v i₀ : ℝ)| = ((v i₀).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs, hi₀]
  have hsup : (Finset.univ.sup fun i : Fin (n + 1) => ‖gridToReal m v i‖₊) = 1 := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => hle i
    · calc (1 : NNReal) = ‖gridToReal m v i₀‖₊ := heq.symm
        _ ≤ Finset.univ.sup fun i : Fin (n + 1) => ‖gridToReal m v i‖₊ :=
          Finset.le_sup (f := fun i : Fin (n + 1) => ‖gridToReal m v i‖₊) (Finset.mem_univ i₀)
  simp [hsup]

private theorem norm_gridToReal_sub_le {m n : ℕ} (hm : 1 ≤ m) {u v : Fin (n + 1) → ℤ}
    (hdiff : ∀ i : Fin (n + 1), (u i - v i).natAbs ≤ 1) :
    ‖gridToReal m u - gridToReal m v‖ ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Pi.norm_def]
  have hle : ∀ i : Fin (n + 1), ‖(gridToReal m u - gridToReal m v) i‖ ≤ 1 / (m : ℝ) := by
    intro i
    change |(u i : ℝ) / (m : ℝ) - (v i : ℝ) / (m : ℝ)| ≤ 1 / (m : ℝ)
    rw [← sub_div, abs_div, abs_of_pos hm_pos]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    have hsub : |(u i : ℝ) - (v i : ℝ)| = ((u i - v i).natAbs : ℝ) := by
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hsub]
    exact_mod_cast hdiff i
  have hsup : (Finset.univ.sup fun i : Fin (n + 1) => ‖(gridToReal m u - gridToReal m v) i‖₊) ≤
      Real.toNNReal (1 / (m : ℝ)) := by
    apply Finset.sup_le
    intro i _
    exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal _ (by positivity)] using hle i)
  have hcoe := NNReal.coe_le_coe.mpr hsup
  simpa [Real.coe_toNNReal _ (by positivity)] using hcoe

end Helpers

open Classical in
/-- Main theorem for card C05:
Continuous-to-discrete reduction for Borsuk–Ulam (`n ≥ 1`). -/
theorem exists_bounded_odd_label_of_no_antipodal (n : ℕ) (hn : 0 < n)
    (f : UnitSphere n → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f)
    (hno : ¬ ∃ x : UnitSphere n, f x = f (antipodal x)) :
    ∃ (m : ℕ) (lam : (Fin (n + 1) → ℤ) → ℤ),
      1 ≤ m ∧
      IsOddLabel m n lam ∧
      NoComplementaryEdge m n lam ∧
      (∀ v : Fin (n + 1) → ℤ, onGridSphere m v → (lam v).natAbs ≤ n) := by
  let h : InfSphere n → (Fin n → ℝ) := fun x =>
    (EuclideanSpace.equiv (Fin n) ℝ) (f (radialProj x) - f (antipodal (radialProj x)))
  have h_cont : Continuous h := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp ?_
    exact (hf.comp (continuous_radialProj n)).sub
      (hf.comp ((continuous_antipodal n).comp (continuous_radialProj n)))
  have h_odd : ∀ x : InfSphere n, h (negInf x) = -h x := by
    intro x
    change (EuclideanSpace.equiv (Fin n) ℝ)
      (f (radialProj (negInf x)) - f (antipodal (radialProj (negInf x)))) =
      -(EuclideanSpace.equiv (Fin n) ℝ) (f (radialProj x) - f (antipodal (radialProj x)))
    rw [radialProj_neg, antipodal_antipodal, ← neg_sub,
      (EuclideanSpace.equiv (Fin n) ℝ).map_neg]
  have h_ne_zero : ∀ x : InfSphere n, h x ≠ 0 := by
    intro x hx
    have hdiff0 : f (radialProj x) - f (antipodal (radialProj x)) = 0 :=
      (EuclideanSpace.equiv (Fin n) ℝ).map_eq_zero_iff.mp hx
    exact hno ⟨radialProj x, sub_eq_zero.mp hdiff0⟩
  haveI : CompactSpace (InfSphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have h_nonempty : (Set.univ : Set (InfSphere n)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := infSphere_nonempty n
    exact ⟨⟨x₀, hx₀⟩, Set.mem_univ _⟩
  obtain ⟨x_min, _, hx_min⟩ := isCompact_univ.exists_isMinOn h_nonempty
    (continuous_norm.comp h_cont).continuousOn
  let ε : ℝ := ‖h x_min‖
  have hε_pos : 0 < ε := norm_pos_iff.mpr (h_ne_zero x_min)
  have hε_le : ∀ x : InfSphere n, ε ≤ ‖h x‖ := fun x => hx_min (Set.mem_univ x)
  have h_unif : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp h_unif ε hε_pos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
  let m : ℕ := k + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
  have hm_lt : (1 : ℝ) / (m : ℝ) < δ := by
    simpa [m, Nat.cast_add, Nat.cast_one] using hk
  let lam : (Fin (n + 1) → ℤ) → ℤ := fun v =>
    if hv : gridToReal m v ∈ InfSphere n then
      coordSignLabel n hn (h ⟨gridToReal m v, hv⟩)
    else 0
  refine ⟨m, lam, hm, ?_, ?_, ?_⟩
  · -- IsOddLabel m n lam
    intro v hv
    have hmv : gridToReal m v ∈ InfSphere n := gridToReal_mem_infSphere hm hv
    have hmnv : gridToReal m (-v) ∈ InfSphere n := by
      rw [gridToReal_neg]
      exact (negInf ⟨gridToReal m v, hmv⟩).2
    have hlam_v : lam v = coordSignLabel n hn (h ⟨gridToReal m v, hmv⟩) := dif_pos hmv
    have hlam_nv : lam (-v) = coordSignLabel n hn (h ⟨gridToReal m (-v), hmnv⟩) := dif_pos hmnv
    constructor
    · rw [hlam_v]
      exact coordSignLabel_ne_zero hn _
    · have hpt : (⟨gridToReal m (-v), hmnv⟩ : InfSphere n) = negInf ⟨gridToReal m v, hmv⟩ := by
        apply Subtype.ext
        exact gridToReal_neg m v
      rw [hlam_nv, hlam_v, hpt, h_odd]
      exact coordSignLabel_neg hn (h_ne_zero ⟨gridToReal m v, hmv⟩)
  · -- NoComplementaryEdge m n lam
    intro u v hu hv hdiff heq
    have hmu : gridToReal m u ∈ InfSphere n := gridToReal_mem_infSphere hm hu
    have hmv : gridToReal m v ∈ InfSphere n := gridToReal_mem_infSphere hm hv
    let a : InfSphere n := ⟨gridToReal m u, hmu⟩
    let b : InfSphere n := ⟨gridToReal m v, hmv⟩
    have hlam_u : lam u = coordSignLabel n hn (h a) := dif_pos hmu
    have hlam_v : lam v = coordSignLabel n hn (h b) := dif_pos hmv
    rw [hlam_u, hlam_v] at heq
    have hdist_ab : dist a b < δ := by
      change dist (gridToReal m u) (gridToReal m v) < δ
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (norm_gridToReal_sub_le hm hdiff) hm_lt
    have hdist_hab : ‖h a - h b‖ < ε := by
      rw [← dist_eq_norm]
      exact hδ hdist_ab
    have hnat : (coordSignLabel n hn (h a)).natAbs = (coordSignLabel n hn (h b)).natAbs := by
      rw [heq, Int.natAbs_neg]
    rw [coordSignLabel_natAbs hn (h a), coordSignLabel_natAbs hn (h b)] at hnat
    have hidx : pickMaxIdx n hn (h a) = pickMaxIdx n hn (h b) :=
      Fin.ext (Nat.succ.inj hnat)
    set i₀ : Fin n := pickMaxIdx n hn (h a)
    have ha_abs : ε ≤ |h a i₀| := by
      rw [← norm_eq_abs_pickMaxIdx hn (h a)]
      exact hε_le a
    have hb_abs : ε ≤ |h b i₀| := by
      rw [hidx, ← norm_eq_abs_pickMaxIdx hn (h b)]
      exact hε_le b
    have hopp : |(h a - h b) i₀| = |h a i₀| + |h b i₀| := by
      change |h a i₀ - h b i₀| = |h a i₀| + |h b i₀|
      unfold coordSignLabel at heq
      dsimp only at heq
      rw [← hidx] at heq
      change (if 0 < h a i₀ then ((i₀ : ℕ) : ℤ) + 1 else -(((i₀ : ℕ) : ℤ) + 1)) =
        -(if 0 < h b i₀ then ((i₀ : ℕ) : ℤ) + 1 else -(((i₀ : ℕ) : ℤ) + 1)) at heq
      by_cases ha_pos : 0 < h a i₀
      · have hb_not_pos : ¬ (0 < h b i₀) := by
          intro hb_pos
          rw [if_pos ha_pos, if_pos hb_pos] at heq
          omega
        have hb_neg : h b i₀ < 0 := by
          have hb_abs_pos : 0 < |h b i₀| := lt_of_lt_of_le hε_pos hb_abs
          exact lt_of_le_of_ne (not_lt.mp hb_not_pos) (abs_pos.mp hb_abs_pos)
        rw [abs_of_pos ha_pos, abs_of_neg hb_neg, abs_of_pos (by linarith)]
        ring
      · have hb_pos : 0 < h b i₀ := by
          by_contra hb_not_pos
          rw [if_neg ha_pos, if_neg hb_not_pos] at heq
          omega
        have ha_neg : h a i₀ < 0 := by
          have ha_abs_pos : 0 < |h a i₀| := lt_of_lt_of_le hε_pos ha_abs
          exact lt_of_le_of_ne (not_lt.mp ha_pos) (abs_pos.mp ha_abs_pos)
        rw [abs_of_neg ha_neg, abs_of_pos hb_pos, abs_of_neg (by linarith)]
        ring
    have hle_norm : |(h a - h b) i₀| ≤ ‖h a - h b‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (h a - h b) i₀
    linarith
  · -- ∀ v, onGridSphere m v → (lam v).natAbs ≤ n
    intro v hv
    have hmv : gridToReal m v ∈ InfSphere n := gridToReal_mem_infSphere hm hv
    have hlam_v : lam v = coordSignLabel n hn (h ⟨gridToReal m v, hmv⟩) := dif_pos hmv
    rw [hlam_v]
    exact coordSignLabel_natAbs_le hn _

end Impl.Topology.DiscreteReduction
