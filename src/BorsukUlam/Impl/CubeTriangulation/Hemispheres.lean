import BorsukUlam.Specs.AlternatingLabel
import Mathlib.Tactic

namespace Impl.CubeTriangulation.Hemispheres

open Specs.CubeTriangulation Specs.AlternatingLabel

private lemma int_eq_of_natAbs_eq_of_mul_nonneg {a b : ℤ}
    (habs : a.natAbs = b.natAbs) (hmul : 0 ≤ a * b) : a = b := by
  rcases le_or_lt 0 a with ha | ha <;> rcases le_or_lt 0 b with hb | hb
  · omega
  · have : a = 0 := by nlinarith
    omega
  · have : b = 0 := by nlinarith
    omega
  · omega

private lemma natAbs_sub_le_one_of_sub_natAbs_le_one {a b : ℤ}
    (h : (a - b).natAbs ≤ 1) : b.natAbs - a.natAbs ≤ 1 := by
  omega

private lemma upperHemi_lowerHemi_disjoint {m k : ℕ} (hm : 1 ≤ m) :
    Disjoint (upperHemiSimplices m (k + 1) (k + 1)) (lowerHemiSimplices m (k + 1) (k + 1)) := by
  rw [Finset.disjoint_left]
  intro σ hup hlow
  simp only [upperHemiSimplices, lowerHemiSimplices, kuhnSimplices, Finset.mem_filter,
    Finset.mem_powersetCard] at hup hlow
  rcases hup with ⟨⟨_, hcard⟩, hvup, hkuhn⟩
  rcases hlow with ⟨_, hvlow, _⟩
  have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
  let S : (Fin (k + 2) → ℤ) → ℕ := fun v => ∑ i : Fin (k + 2), (v i).natAbs
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := σ.exists_min_image S hne
  have hw₀_le : ∀ v ∈ σ, ∀ i : Fin (k + 2), (w₀ i).natAbs ≤ (v i).natAbs := by
    intro v hv
    rcases hkuhn.2.1 w₀ hw₀_mem v hv with hle | hge
    · exact hle
    · have hsum_le : S v ≤ S w₀ := Finset.sum_le_sum (fun i _ => hge i)
      have hsum_eq : S v = S w₀ := le_antisymm hsum_le (hw₀_min v hv)
      intro i
      exact le_of_eq
        ((Finset.sum_eq_sum_iff_of_le (fun j _ => hge j)).mp hsum_eq i (Finset.mem_univ i)).symm
  have hw₀_sph : onGridSphere m w₀ := (hvup w₀ hw₀_mem).1
  obtain ⟨j₀, hj₀⟩ := hw₀_sph.2
  have hlast_eq : ∀ v ∈ σ, v (Fin.last (k + 1)) = 0 := fun v hv =>
    le_antisymm (hvlow v hv).2 (hvup v hv).2
  have hj₀_ne : j₀ ≠ Fin.last (k + 1) := by
    intro heq
    rw [heq, hlast_eq w₀ hw₀_mem, Int.natAbs_zero] at hj₀
    omega
  let f : (Fin (k + 2) → ℤ) → ℕ := fun v => ∑ i : Fin (k + 2), ((v i).natAbs - (w₀ i).natAbs)
  have hinj : Set.InjOn f σ := by
    intro u hu v hv huv
    have hSuv : S u = S v := by
      have hSu : f u + S w₀ = S u := by
        dsimp [f, S]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Nat.sub_add_cancel (hw₀_le u hu i)
      have hSv : f v + S w₀ = S v := by
        dsimp [f, S]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Nat.sub_add_cancel (hw₀_le v hv i)
      omega
    have habs_eq : ∀ i : Fin (k + 2), (u i).natAbs = (v i).natAbs := by
      rcases hkuhn.2.1 u hu v hv with hle | hge
      · exact fun i =>
          (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hSuv i (Finset.mem_univ i)
      · exact fun i =>
          ((Finset.sum_eq_sum_iff_of_le (fun j _ => hge j)).mp hSuv.symm i
            (Finset.mem_univ i)).symm
    funext i
    exact int_eq_of_natAbs_eq_of_mul_nonneg (habs_eq i) (hkuhn.1 u hu v hv i)
  have hmap : ∀ v ∈ σ, f v ∈ Finset.range (k + 1) := by
    intro v hv
    rw [Finset.mem_range, Nat.lt_succ_iff]
    let T : Finset (Fin (k + 2)) := (Finset.univ.erase j₀).erase (Fin.last (k + 1))
    have hT_card : T.card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj₀_ne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    have hf_eq : f v = ∑ i ∈ T, ((v i).natAbs - (w₀ i).natAbs) := by
      dsimp [f]
      symm
      refine Finset.sum_subset
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) ?_
      intro i _ hiT
      have hmem : i = Fin.last (k + 1) ∨ i = j₀ := by
        by_contra hne'
        push_neg at hne'
        exact hiT (Finset.mem_erase.mpr ⟨hne'.1, Finset.mem_erase.mpr ⟨hne'.2, Finset.mem_univ i⟩⟩)
      rcases hmem with hi_eq | hi_eq
      · rw [hi_eq, hlast_eq v hv, hlast_eq w₀ hw₀_mem]
        simp
      · rw [hi_eq]
        have hv_le : (v j₀).natAbs ≤ m := (hvup v hv).1.1 j₀
        have hw_le : m ≤ (v j₀).natAbs := hj₀ ▸ hw₀_le v hv j₀
        have hv_eq : (v j₀).natAbs = m := le_antisymm hv_le hw_le
        omega
    rw [hf_eq]
    calc
      ∑ i ∈ T, ((v i).natAbs - (w₀ i).natAbs)
          ≤ ∑ _i ∈ T, 1 := Finset.sum_le_sum fun i _ =>
            natAbs_sub_le_one_of_sub_natAbs_le_one (hkuhn.2.2 w₀ hw₀_mem v hv i)
      _ = T.card := by simp
      _ = k := hT_card
  have hle := Finset.card_le_card_of_injOn f hmap hinj
  rw [Finset.card_range] at hle
  omega

open Classical in
/-- Positive alternating `(k + 1)`-simplices on `S_m^{k+1}` split disjointly
into upper-hemisphere and lower-hemisphere simplices. -/
theorem card_posAltSimplices_eq_upper_add_lower {m k : ℕ} (hm : 1 ≤ m)
    (lam : (Fin (k + 2) → ℤ) → ℤ) :
    (posAltSimplices m (k + 1) lam).card =
      (upperPosAltSimplices m (k + 1) lam).card +
      (lowerPosAltSimplices m (k + 1) lam).card := by
  have hunion :
      upperPosAltSimplices m (k + 1) lam ∪ lowerPosAltSimplices m (k + 1) lam =
        posAltSimplices m (k + 1) lam := by
    ext σ
    simp only [Finset.mem_union, upperPosAltSimplices, lowerPosAltSimplices, posAltSimplices,
      upperHemiSimplices, lowerHemiSimplices, sphereSimplices, kuhnSimplices,
      Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro (⟨⟨hsub, hup, hkuhn⟩, halt⟩ | ⟨⟨hsub, hlow, hkuhn⟩, halt⟩)
      · exact ⟨⟨hsub, fun v hv => (hup v hv).1, hkuhn⟩, halt⟩
      · exact ⟨⟨hsub, fun v hv => (hlow v hv).1, hkuhn⟩, halt⟩
    · rintro ⟨⟨hsub, hsph, hkuhn⟩, halt⟩
      by_cases hup : ∀ v ∈ σ, 0 ≤ v (Fin.last (k + 1))
      · exact Or.inl ⟨⟨hsub, fun v hv => ⟨hsph v hv, hup v hv⟩, hkuhn⟩, halt⟩
      · push_neg at hup
        obtain ⟨u, hu, hu_neg⟩ := hup
        refine Or.inr ⟨⟨hsub, fun v hv => ⟨hsph v hv, ?_⟩, hkuhn⟩, halt⟩
        have hmul := hkuhn.1 u hu v hv (Fin.last (k + 1))
        nlinarith
  have hdisj : Disjoint (upperPosAltSimplices m (k + 1) lam) (lowerPosAltSimplices m (k + 1) lam) :=
    (upperHemi_lowerHemi_disjoint hm).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

private lemma isNegAlt_image_neg_of_isPosAlt {r : ℕ} {S : Finset ℤ}
    (h : IsPosAlt r S) : IsNegAlt r (S.image (- ·)) := by
  rcases h with ⟨a, ha, hpos, rfl⟩
  refine ⟨a, ha, hpos, ?_⟩
  rw [Finset.image_image]
  congr 1
  ext i
  dsimp [Function.comp_def]
  ring

private lemma isPosAlt_image_neg_of_isNegAlt {r : ℕ} {S : Finset ℤ}
    (h : IsNegAlt r S) : IsPosAlt r (S.image (- ·)) := by
  rcases h with ⟨a, ha, hpos, rfl⟩
  refine ⟨a, ha, hpos, ?_⟩
  rw [Finset.image_image]
  congr 1
  ext i
  dsimp [Function.comp_def]
  ring

private lemma image_neg_mem_gridCube {m d : ℕ} {σ : Finset (Fin d → ℤ)}
    (h : σ ⊆ gridCubeFinset m d) : σ.image (- ·) ⊆ gridCubeFinset m d := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  have hvmem := h hv
  simp only [gridCubeFinset, Fintype.mem_piFinset, Finset.mem_Icc] at hvmem ⊢
  intro i
  have := hvmem i
  change -(m : ℤ) ≤ -(v i) ∧ -(v i) ≤ m
  omega

private lemma isReflectedKuhn_image_neg {d : ℕ} {σ : Finset (Fin d → ℤ)}
    (h : IsReflectedKuhn σ) : IsReflectedKuhn (σ.image (- ·)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u' hu' v' hv' i
    rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    simpa [mul_comm] using h.1 u hu v hv i
  · intro u' hu' v' hv'
    rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    simpa using h.2.1 u hu v hv
  · intro u' hu' v' hv' i
    rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    have hsub := h.2.2 u hu v hv i
    have heq : (-u) i - (-v) i = -(u i - v i) := by
      change -u i - (-v i) = -(u i - v i)
      ring
    rw [heq, Int.natAbs_neg]
    exact hsub

private lemma onGridSphere_neg {m d : ℕ} {v : Fin d → ℤ}
    (h : onGridSphere m v) : onGridSphere m (-v) := by
  refine ⟨fun i => by simpa using h.1 i, ?_⟩
  rcases h.2 with ⟨i, hi⟩
  exact ⟨i, by simpa using hi⟩

private lemma image_lam_image_neg {m k : ℕ} {lam : (Fin (k + 1) → ℤ) → ℤ}
    (hodd : IsOddLabel m k lam) {σ : Finset (Fin (k + 1) → ℤ)}
    (hsph : ∀ v ∈ σ, onGridSphere m v) :
    (σ.image (- ·)).image lam = (σ.image lam).image (- ·) := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨lam v, ⟨v, hv, rfl⟩, (hodd v (hsph v hv)).2.symm⟩
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨-v, ⟨v, hv, rfl⟩, (hodd v (hsph v hv)).2⟩

private lemma image_neg_involutive {α : Type*} [InvolutiveNeg α] [DecidableEq α]
    (σ : Finset α) : (σ.image (- ·)).image (- ·) = σ := by
  rw [Finset.image_image]
  simp

/-- For an odd labeling, the antipodal bijection identifies positive alternating
simplices in the lower hemisphere with negative alternating simplices in the upper hemisphere. -/
theorem card_lowerPosAlt_eq_upperNegAlt {m k : ℕ} (_hm : 1 ≤ m)
    (lam : (Fin (k + 2) → ℤ) → ℤ)
    (hodd : IsOddLabel m (k + 1) lam) :
    (lowerPosAltSimplices m (k + 1) lam).card =
      (upperNegAltSimplices m (k + 1) lam).card := by
  refine Finset.card_bij (fun σ _ => σ.image (- ·)) ?_ ?_ ?_
  · intro σ hσ
    simp only [lowerPosAltSimplices, lowerHemiSimplices, kuhnSimplices, Finset.mem_filter,
      Finset.mem_powersetCard] at hσ
    rcases hσ with ⟨⟨⟨hsub, hcard⟩, hlow, hkuhn⟩, halt⟩
    simp only [upperNegAltSimplices, upperHemiSimplices, kuhnSimplices, Finset.mem_filter,
      Finset.mem_powersetCard]
    refine ⟨⟨⟨image_neg_mem_gridCube hsub, ?_⟩, ?_, isReflectedKuhn_image_neg hkuhn⟩, ?_⟩
    · rwa [Finset.card_image_of_injective _ neg_injective]
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      refine ⟨onGridSphere_neg (hlow v hv).1, ?_⟩
      have hle : v (Fin.last (k + 1)) ≤ 0 := (hlow v hv).2
      change 0 ≤ -v (Fin.last (k + 1))
      omega
    · rw [image_lam_image_neg hodd (fun v hv => (hlow v hv).1)]
      exact isNegAlt_image_neg_of_isPosAlt halt
  · intro σ₁ _ σ₂ _ h
    have := congrArg (fun τ : Finset (Fin (k + 2) → ℤ) => τ.image (- ·)) h
    simpa [image_neg_involutive] using this
  · intro τ hτ
    refine ⟨τ.image (- ·), ?_, image_neg_involutive τ⟩
    simp only [upperNegAltSimplices, upperHemiSimplices, kuhnSimplices, Finset.mem_filter,
      Finset.mem_powersetCard] at hτ
    rcases hτ with ⟨⟨⟨hsub, hcard⟩, hup, hkuhn⟩, halt⟩
    simp only [lowerPosAltSimplices, lowerHemiSimplices, kuhnSimplices, Finset.mem_filter,
      Finset.mem_powersetCard]
    refine ⟨⟨⟨image_neg_mem_gridCube hsub, ?_⟩, ?_, isReflectedKuhn_image_neg hkuhn⟩, ?_⟩
    · rwa [Finset.card_image_of_injective _ neg_injective]
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      refine ⟨onGridSphere_neg (hup v hv).1, ?_⟩
      have hge : 0 ≤ v (Fin.last (k + 1)) := (hup v hv).2
      change -v (Fin.last (k + 1)) ≤ 0
      omega
    · rw [image_lam_image_neg hodd (fun v hv => (hup v hv).1)]
      exact isPosAlt_image_neg_of_isNegAlt halt

private lemma liftEquator_neg {k : ℕ} (v : Fin (k + 1) → ℤ) :
    liftEquator (-v) = -liftEquator v := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [liftEquator]
  · intro j
    simp [liftEquator]

private lemma liftEquator_injective {k : ℕ} :
    Function.Injective (liftEquator (k := k)) := by
  intro u v h
  ext i
  have := congrFun h (Fin.castSucc i)
  simpa [liftEquator] using this

private lemma onGridSphere_liftEquator_iff {m k : ℕ} (hm : 1 ≤ m) (v : Fin (k + 1) → ℤ) :
    onGridSphere m (liftEquator v) ↔ onGridSphere m v := by
  have hcube : inGridCube m (liftEquator v) ↔ inGridCube m v := by
    constructor
    · intro h i
      simpa [liftEquator] using h (Fin.castSucc i)
    · intro h j
      refine Fin.lastCases ?_ ?_ j
      · simp [liftEquator]
      · intro i
        simpa [liftEquator] using h i
  have hex : (∃ j : Fin (k + 2), (liftEquator v j).natAbs = m) ↔
      (∃ i : Fin (k + 1), (v i).natAbs = m) := by
    constructor
    · rintro ⟨j, hj⟩
      induction j using Fin.lastCases with
      | last =>
        simp [liftEquator] at hj
        omega
      | cast i =>
        simp [liftEquator] at hj
        exact ⟨i, hj⟩
    · rintro ⟨i, hi⟩
      exact ⟨Fin.castSucc i, by simpa [liftEquator] using hi⟩
  exact and_congr hcube hex

private lemma liftEquator_proj_eq {k : ℕ} {w : Fin (k + 2) → ℤ}
    (hw : w (Fin.last (k + 1)) = 0) :
    liftEquator (fun i : Fin (k + 1) => w (Fin.castSucc i)) = w := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [liftEquator, hw]
  · intro i
    simp [liftEquator]

/-- Restricting a labeling to the equator via `liftEquator` preserves oddness and
the no-complementary-edge property, and preserves the count of positive alternating facets. -/
theorem equator_restrict_preserves_and_card_eq {m k : ℕ} (hm : 1 ≤ m)
    (lam : (Fin (k + 2) → ℤ) → ℤ)
    (hodd : IsOddLabel m (k + 1) lam)
    (hnc : NoComplementaryEdge m (k + 1) lam) :
    let lam' : (Fin (k + 1) → ℤ) → ℤ := fun v => lam (liftEquator v)
    IsOddLabel m k lam' ∧
    NoComplementaryEdge m k lam' ∧
    (equatorPosAltFacets m k lam).card = (posAltSimplices m k lam').card := by
  intro lam'
  have hodd' : IsOddLabel m k lam' := by
    intro v hv
    have hv' := (onGridSphere_liftEquator_iff hm v).mpr hv
    have h1 := hodd (liftEquator v) hv'
    refine ⟨h1.1, ?_⟩
    dsimp [lam']
    rw [liftEquator_neg, h1.2]
  have hnc' : NoComplementaryEdge m k lam' := by
    intro u v hu hv hdiff
    have hu' := (onGridSphere_liftEquator_iff hm u).mpr hu
    have hv' := (onGridSphere_liftEquator_iff hm v).mpr hv
    refine hnc (liftEquator u) (liftEquator v) hu' hv' ?_
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [liftEquator]
    · intro i
      simpa [liftEquator] using hdiff i
  refine ⟨hodd', hnc', ?_⟩
  symm
  refine Finset.card_bij (fun σ _ => σ.image liftEquator) ?_ ?_ ?_
  · intro σ hσ
    simp only [posAltSimplices, sphereSimplices, kuhnSimplices, Finset.mem_filter,
      Finset.mem_powersetCard] at hσ
    rcases hσ with ⟨⟨⟨hsub, hcard⟩, hsph, hkuhn⟩, halt⟩
    simp only [equatorPosAltFacets, equatorSimplices, kuhnSimplices, Finset.mem_filter,
      Finset.mem_powersetCard]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      have hvmem := hsub hv
      simp only [gridCubeFinset, Fintype.mem_piFinset, Finset.mem_Icc] at hvmem ⊢
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [liftEquator]
      · intro i
        simpa [liftEquator] using hvmem i
    · rwa [Finset.card_image_of_injective _ liftEquator_injective]
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      refine ⟨(onGridSphere_liftEquator_iff hm v).mpr (hsph v hv), ?_⟩
      simp [liftEquator]
    · refine ⟨?_, ?_, ?_⟩
      · intro u' hu' v' hv' j
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        refine Fin.lastCases ?_ ?_ j
        · simp [liftEquator]
        · intro i
          simpa [liftEquator] using hkuhn.1 u hu v hv i
      · intro u' hu' v' hv'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        rcases hkuhn.2.1 u hu v hv with hle | hge
        · left
          intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [liftEquator]
          · intro i
            simpa [liftEquator] using hle i
        · right
          intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [liftEquator]
          · intro i
            simpa [liftEquator] using hge i
      · intro u' hu' v' hv' j
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        refine Fin.lastCases ?_ ?_ j
        · simp [liftEquator]
        · intro i
          simpa [liftEquator] using hkuhn.2.2 u hu v hv i
    · rw [Finset.image_image]
      exact halt
  · intro σ₁ _ σ₂ _ h
    change σ₁.image liftEquator = σ₂.image liftEquator at h
    ext v
    have hmem : liftEquator v ∈ σ₁.image liftEquator ↔ liftEquator v ∈ σ₂.image liftEquator := by
      rw [h]
    simpa [Finset.mem_image, liftEquator_injective.eq_iff] using hmem
  · intro τ hτ
    simp only [equatorPosAltFacets, equatorSimplices, kuhnSimplices, Finset.mem_filter,
      Finset.mem_powersetCard] at hτ
    rcases hτ with ⟨⟨⟨hsub, hcard⟩, heq, hkuhn⟩, halt⟩
    let proj : (Fin (k + 2) → ℤ) → (Fin (k + 1) → ℤ) := fun w i => w (Fin.castSucc i)
    let σ : Finset (Fin (k + 1) → ℤ) := τ.image proj
    have hproj_eq : σ.image liftEquator = τ := by
      rw [Finset.image_image]
      ext w
      simp only [Finset.mem_image, Function.comp_def]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rwa [liftEquator_proj_eq (heq u hu).2]
      · intro hw
        exact ⟨w, hw, liftEquator_proj_eq (heq w hw).2⟩
    have hinj_on : Set.InjOn proj τ := by
      intro u hu v hv huv
      have h1 := liftEquator_proj_eq (heq u hu).2
      have h2 := liftEquator_proj_eq (heq v hv).2
      have hproj : liftEquator (proj u) = liftEquator (proj v) := congrArg liftEquator huv
      rw [h1, h2] at hproj
      exact hproj
    refine ⟨σ, ?_, hproj_eq⟩
    simp only [posAltSimplices, sphereSimplices, kuhnSimplices, Finset.mem_filter,
      Finset.mem_powersetCard]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      have hwmem := hsub hw
      simp only [gridCubeFinset, Fintype.mem_piFinset, Finset.mem_Icc] at hwmem ⊢
      intro i
      exact hwmem (Fin.castSucc i)
    · rw [Finset.card_image_of_injOn hinj_on, hcard]
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      rw [← onGridSphere_liftEquator_iff hm (proj w), liftEquator_proj_eq (heq w hw).2]
      exact (heq w hw).1
    · refine ⟨?_, ?_, ?_⟩
      · intro u hu v hv i
        rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
        rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
        exact hkuhn.1 u' hu' v' hv' (Fin.castSucc i)
      · intro u hu v hv
        rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
        rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
        rcases hkuhn.2.1 u' hu' v' hv' with hle | hge
        · left; intro i; exact hle (Fin.castSucc i)
        · right; intro i; exact hge (Fin.castSucc i)
      · intro u hu v hv i
        rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
        rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
        exact hkuhn.2.2 u' hu' v' hv' (Fin.castSucc i)
    · have himg : σ.image lam' = τ.image lam := by
        conv_rhs => rw [← hproj_eq, Finset.image_image]
        rfl
      rw [himg]
      exact halt

private lemma isPosAlt_zero_singleton (z : ℤ) : IsPosAlt 0 {z} ↔ 0 < z := by
  constructor
  · rintro ⟨a, _, hpos, hS⟩
    have hz : z ∈ ({z} : Finset ℤ) := Finset.mem_singleton_self z
    rw [hS] at hz
    rcases Finset.mem_image.mp hz with ⟨i, _, hi⟩
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have h0 := hpos 0
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one, one_mul] at hi
    omega
  · intro hz
    refine ⟨fun _ => z.natAbs, ?_, ?_, ?_⟩
    · intro i j hij
      exfalso
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      omega
    · intro _
      exact Int.natAbs_pos.mpr (ne_of_gt hz)
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        rw [hx]
        exact ⟨0, by simp [Int.natAbs_of_nonneg (le_of_lt hz)]⟩
      · rintro ⟨i, hi⟩
        rw [← hi, Fin.eq_zero i]
        simp [Int.natAbs_of_nonneg (le_of_lt hz)]

private lemma singleton_mem_posAltSimplices_zero_iff {m : ℕ}
    (lam : (Fin 1 → ℤ) → ℤ) (v : Fin 1 → ℤ) :
    ({v} : Finset (Fin 1 → ℤ)) ∈ posAltSimplices m 0 lam ↔
      onGridSphere m v ∧ 0 < lam v := by
  simp only [posAltSimplices, sphereSimplices, kuhnSimplices, Finset.mem_filter,
    Finset.mem_powersetCard, Finset.singleton_subset_iff, Finset.card_singleton,
    Finset.mem_singleton, forall_eq, Finset.image_singleton, isPosAlt_zero_singleton]
  constructor
  · rintro ⟨⟨_, hsph, _⟩, hlam⟩
    exact ⟨hsph, hlam⟩
  · rintro ⟨hsph, hlam⟩
    refine ⟨⟨⟨?_, trivial⟩, hsph, ?_⟩, hlam⟩
    · simp only [gridCubeFinset, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hi := hsph.1 i
      omega
    · refine ⟨?_, ?_, ?_⟩
      · intro u hu w hw i
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
        exact mul_self_nonneg (v i)
      · intro u hu w hw
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
        exact Or.inl fun _ => le_rfl
      · intro u hu w hw i
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
        simp

/-- Base case `k = 0`: an odd labeling on `S_m^0 = {-m, +m}` has exactly one
positive alternating `0`-simplex. -/
theorem card_posAltSimplices_zero {m : ℕ} (_hm : 1 ≤ m)
    (lam : (Fin 1 → ℤ) → ℤ)
    (hodd : IsOddLabel m 0 lam) :
    (posAltSimplices m 0 lam).card = 1 := by
  let vp : Fin 1 → ℤ := fun _ => (m : ℤ)
  let vn : Fin 1 → ℤ := fun _ => -(m : ℤ)
  have hvp_sph : onGridSphere m vp :=
    ⟨fun _ => by simp [vp], ⟨0, by simp [vp]⟩⟩
  have hvn_sph : onGridSphere m vn :=
    ⟨fun _ => by simp [vn], ⟨0, by simp [vn]⟩⟩
  have hvn_eq : vn = -vp := by
    ext i
    simp [vp, vn]
  have hmem_iff : ∀ σ : Finset (Fin 1 → ℤ),
      σ ∈ posAltSimplices m 0 lam ↔
        (σ = {vp} ∧ 0 < lam vp) ∨ (σ = {vn} ∧ 0 < lam vn) := by
    intro σ
    constructor
    · intro hσ
      have hcard : σ.card = 1 := by
        simp only [posAltSimplices, sphereSimplices, kuhnSimplices, Finset.mem_filter,
          Finset.mem_powersetCard] at hσ
        exact hσ.1.1.2
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      obtain ⟨hv_sph, hv_pos⟩ := (singleton_mem_posAltSimplices_zero_iff lam v).mp hσ
      obtain ⟨i, hi⟩ := hv_sph.2
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      have hv0 : v 0 = (m : ℤ) ∨ v 0 = -(m : ℤ) := by omega
      rcases hv0 with hv0 | hv0
      · have hv_eq : v = vp := by
          ext j
          rw [Fin.eq_zero j]
          exact hv0
        subst hv_eq
        exact Or.inl ⟨rfl, hv_pos⟩
      · have hv_eq : v = vn := by
          ext j
          rw [Fin.eq_zero j]
          exact hv0
        subst hv_eq
        exact Or.inr ⟨rfl, hv_pos⟩
    · rintro (⟨rfl, hpos⟩ | ⟨rfl, hpos⟩)
      · exact (singleton_mem_posAltSimplices_zero_iff lam vp).mpr ⟨hvp_sph, hpos⟩
      · exact (singleton_mem_posAltSimplices_zero_iff lam vn).mpr ⟨hvn_sph, hpos⟩
  have hodd_vp := hodd vp hvp_sph
  have hlam_vn : lam vn = -lam vp := by
    rw [hvn_eq]
    exact hodd_vp.2
  rcases lt_or_gt_of_ne hodd_vp.1 with hneg | hpos
  · have hset : posAltSimplices m 0 lam = {{vn}} := by
      ext σ
      rw [hmem_iff, Finset.mem_singleton]
      constructor
      · rintro (⟨_, hpos'⟩ | ⟨rfl, _⟩)
        · omega
        · rfl
      · rintro rfl
        exact Or.inr ⟨rfl, by omega⟩
    rw [hset, Finset.card_singleton]
  · have hset : posAltSimplices m 0 lam = {{vp}} := by
      ext σ
      rw [hmem_iff, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨_, hpos'⟩)
        · rfl
        · omega
      · rintro rfl
        exact Or.inl ⟨rfl, hpos⟩
    rw [hset, Finset.card_singleton]

end Impl.CubeTriangulation.Hemispheres
