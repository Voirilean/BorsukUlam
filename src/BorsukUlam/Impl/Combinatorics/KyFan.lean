import BorsukUlam.Specs.AlternatingLabel
import BorsukUlam.Impl.CubeTriangulation.Pseudomanifold
import BorsukUlam.Impl.Combinatorics.AlternatingParity
import BorsukUlam.Impl.CubeTriangulation.Hemispheres
import Mathlib.Tactic

namespace Impl.Combinatorics.KyFan

open Specs.CubeTriangulation Specs.AlternatingLabel
open Impl.CubeTriangulation.Pseudomanifold
open Impl.Combinatorics.AlternatingParity
open Impl.CubeTriangulation.Hemispheres

private lemma sum_mod_two {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, f x % 2) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    omega

private lemma onEquator_imp_inUpperHemi {m k : ℕ} {v : Fin (k + 1) → ℤ}
    (hv : onEquator m k v) : inUpperHemi m k v :=
  ⟨hv.1, le_of_eq hv.2.symm⟩

private lemma equatorSimplices_subset_upperHemiSimplices (m k r : ℕ) :
    equatorSimplices m k r ⊆ upperHemiSimplices m k r := by
  intro τ hτ
  simp only [equatorSimplices, upperHemiSimplices, kuhnSimplices, Finset.mem_filter,
    Finset.mem_powersetCard] at hτ ⊢
  exact ⟨hτ.1, fun v hv => onEquator_imp_inUpperHemi (hτ.2.1 v hv), hτ.2.2⟩

private lemma erase_mem_upperHemiSimplices {m k : ℕ}
    {σ : Finset (Fin (k + 2) → ℤ)}
    (hσ : σ ∈ upperHemiSimplices m (k + 1) (k + 1))
    {w : Fin (k + 2) → ℤ} (hw : w ∈ σ) :
    σ.erase w ∈ upperHemiSimplices m (k + 1) k := by
  simp only [upperHemiSimplices, kuhnSimplices, Finset.mem_filter,
    Finset.mem_powersetCard] at hσ ⊢
  rcases hσ with ⟨⟨hsub, hcard⟩, hhemi, hkuhn⟩
  refine ⟨⟨Finset.Subset.trans (Finset.erase_subset w σ) hsub, ?_⟩, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hw, hcard]; omega
  · exact fun v hv => hhemi v (Finset.mem_of_mem_erase hv)
  · refine ⟨?_, ?_, ?_⟩
    · exact fun u hu v hv => hkuhn.1 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    · exact fun u hu v hv => hkuhn.2.1 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    · exact fun u hu v hv => hkuhn.2.2 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)

open Classical in
private lemma card_upperPosAltFacets_filter_eq_posAltFacets {m k : ℕ}
    (lam : (Fin (k + 2) → ℤ) → ℤ)
    {σ : Finset (Fin (k + 2) → ℤ)}
    (hσ : σ ∈ upperHemiSimplices m (k + 1) (k + 1)) :
    (((upperHemiSimplices m (k + 1) k).filter (fun τ => IsPosAlt k (Finset.image lam τ))).filter
      (fun τ => τ ⊆ σ)).card =
      (posAltFacets k lam σ).card := by
  classical
  symm
  refine Finset.card_bij (fun w _ => σ.erase w) ?_ ?_ ?_
  · intro w hw
    simp only [posAltFacets, Finset.mem_filter] at hw
    simp only [Finset.mem_filter]
    exact ⟨⟨erase_mem_upperHemiSimplices hσ hw.1, hw.2⟩, Finset.erase_subset w σ⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [posAltFacets, Finset.mem_filter] at hw₁ hw₂
    by_contra hne
    have hmem : w₂ ∈ σ.erase w₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hw₂.1⟩
    dsimp only at heq
    rw [heq] at hmem
    exact Finset.not_mem_erase w₂ σ hmem
  · intro τ hτ
    simp only [Finset.mem_filter] at hτ
    rcases hτ with ⟨⟨hτ_up, hτ_alt⟩, hτ_sub⟩
    have hτ_card : τ.card = k + 1 := by
      simp only [upperHemiSimplices, kuhnSimplices, Finset.mem_filter,
        Finset.mem_powersetCard] at hτ_up
      exact hτ_up.1.2
    have hσ_card : σ.card = k + 2 := by
      simp only [upperHemiSimplices, kuhnSimplices, Finset.mem_filter,
        Finset.mem_powersetCard] at hσ
      exact hσ.1.2
    have hsdiff_card : (σ \ τ).card = 1 := by
      rw [Finset.card_sdiff hτ_sub, hσ_card, hτ_card]; omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hw_sdiff : w ∈ σ \ τ := by rw [hw_eq]; exact Finset.mem_singleton_self w
    rw [Finset.mem_sdiff] at hw_sdiff
    have hτ_eq : σ.erase w = τ := by
      ext x
      rw [Finset.mem_erase]
      constructor
      · rintro ⟨hxne, hxσ⟩
        by_contra hxτ
        have hxs : x ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hxσ, hxτ⟩
        rw [hw_eq, Finset.mem_singleton] at hxs
        exact hxne hxs
      · intro hxτ
        exact ⟨fun hxw => hw_sdiff.2 (hxw ▸ hxτ), hτ_sub hxτ⟩
    refine ⟨w, ?_, hτ_eq⟩
    simp only [posAltFacets, Finset.mem_filter]
    exact ⟨hw_sdiff.1, hτ_eq ▸ hτ_alt⟩

/-- **Ky Fan's Combinatorial Lemma** on the reflected Kuhn triangulation of `S_m^n`:
any odd labeling without complementary edges has an odd number of positive alternating
`n`-simplices. -/
theorem odd_card_posAltSimplices {n m : ℕ} (hm : 1 ≤ m) :
    ∀ (lam : (Fin (n + 1) → ℤ) → ℤ),
      IsOddLabel m n lam →
      NoComplementaryEdge m n lam →
      Odd (posAltSimplices m n lam).card := by
  classical
  induction n with
  | zero =>
    intro lam hodd _
    rw [card_posAltSimplices_zero hm lam hodd]
    exact odd_one
  | @succ k ih =>
    intro lam hodd hnc
    let T := (upperHemiSimplices m (k + 1) k).filter (fun τ => IsPosAlt k (τ.image lam))
    let S := upperHemiSimplices m (k + 1) (k + 1)
    -- Double-counting incidence pairs `(τ, σ)` with `τ ∈ T`, `σ ∈ S`, `τ ⊆ σ`.
    have hdouble :
        (∑ τ ∈ T, (upperCofacets m k τ).card) =
          ∑ σ ∈ S, (posAltFacets k lam σ).card := by
      have h1 : (∑ τ ∈ T, (upperCofacets m k τ).card) =
          ∑ τ ∈ T, ∑ σ ∈ S, if τ ⊆ σ then 1 else 0 := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp only [upperCofacets, S, Finset.card_filter]
      have h2 : (∑ σ ∈ S, (posAltFacets k lam σ).card) =
          ∑ σ ∈ S, ∑ τ ∈ T, if τ ⊆ σ then 1 else 0 := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [← card_upperPosAltFacets_filter_eq_posAltFacets lam hσ]
        simp only [T, Finset.card_filter]
      rw [h1, h2, Finset.sum_comm]
    -- Parity of the left-hand side via C01 and C03 (equator restriction + IH).
    have hlhs_odd : Odd (∑ τ ∈ T, (upperCofacets m k τ).card) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not T
        (fun τ => τ ∈ equatorSimplices m (k + 1) k)
        (fun τ => (upperCofacets m k τ).card)
      have hTeq : T.filter (fun τ => τ ∈ equatorSimplices m (k + 1) k) =
          equatorPosAltFacets m k lam := by
        ext τ
        simp only [T, equatorPosAltFacets, Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, halt⟩, heq⟩
          exact ⟨heq, halt⟩
        · rintro ⟨heq, halt⟩
          exact ⟨⟨equatorSimplices_subset_upperHemiSimplices m (k + 1) k heq, halt⟩, heq⟩
      have hsum_eq : (∑ τ ∈ T.filter (fun τ => τ ∈ equatorSimplices m (k + 1) k),
          (upperCofacets m k τ).card) = (equatorPosAltFacets m k lam).card := by
        rw [hTeq]
        calc
          (∑ τ ∈ equatorPosAltFacets m k lam, (upperCofacets m k τ).card)
              = ∑ _τ ∈ equatorPosAltFacets m k lam, 1 := by
                refine Finset.sum_congr rfl fun τ hτ => ?_
                simp only [equatorPosAltFacets, Finset.mem_filter] at hτ
                exact upperCofacets_card_of_equator hm hτ.1
          _ = (equatorPosAltFacets m k lam).card := by simp
      have hsum_neq : (∑ τ ∈ T.filter (fun τ => τ ∉ equatorSimplices m (k + 1) k),
          (upperCofacets m k τ).card) =
          2 * (T.filter (fun τ => τ ∉ equatorSimplices m (k + 1) k)).card := by
        calc
          (∑ τ ∈ T.filter (fun τ => τ ∉ equatorSimplices m (k + 1) k),
              (upperCofacets m k τ).card)
              = ∑ _τ ∈ T.filter (fun τ => τ ∉ equatorSimplices m (k + 1) k), 2 := by
                refine Finset.sum_congr rfl fun τ hτ => ?_
                simp only [T, Finset.mem_filter] at hτ
                exact upperCofacets_card_of_not_equator hm hτ.1.1 hτ.2
          _ = 2 * (T.filter (fun τ => τ ∉ equatorSimplices m (k + 1) k)).card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hrestr := equator_restrict_preserves_and_card_eq hm lam hodd hnc
      dsimp only at hrestr
      rcases hrestr with ⟨hodd', hnc', hcard_eq⟩
      have hih := ih (fun v => lam (liftEquator v)) hodd' hnc'
      rw [← hcard_eq] at hih
      rw [← hsplit, hsum_eq, hsum_neq]
      rcases hih with ⟨c, hc⟩
      refine ⟨c + (T.filter (fun τ => τ ∉ equatorSimplices m (k + 1) k)).card, ?_⟩
      omega
    -- Parity of the right-hand side via C02 and C03 (hemisphere decomposition + antipodal).
    have hrhs_mod : (∑ σ ∈ S, (posAltFacets k lam σ).card) % 2 =
        (posAltSimplices m (k + 1) lam).card % 2 := by
      have hterm : ∀ σ ∈ S, (posAltFacets k lam σ).card % 2 =
          ((if IsPosAlt (k + 1) (σ.image lam) then 1 else 0) +
            (if IsNegAlt (k + 1) (σ.image lam) then 1 else 0)) := by
        intro σ hσ
        have hσ_mem := hσ
        simp only [S, upperHemiSimplices, kuhnSimplices, Finset.mem_filter,
          Finset.mem_powersetCard] at hσ_mem
        rcases hσ_mem with ⟨⟨_, hcard⟩, hhemi, hkuhn⟩
        have hnz : ∀ v ∈ σ, lam v ≠ 0 := fun v hv => (hodd v (hhemi v hv).1).1
        have hnc_σ : ∀ u ∈ σ, ∀ v ∈ σ, lam u ≠ -lam v := fun u hu v hv =>
          hnc u v (hhemi u hu).1 (hhemi v hv).1 (hkuhn.2.2 u hu v hv)
        have hiff := odd_card_posAltFacets_iff lam σ hcard hnz hnc_σ
        have hdisj : ¬ (IsPosAlt (k + 1) (σ.image lam) ∧ IsNegAlt (k + 1) (σ.image lam)) :=
          not_posAlt_and_negAlt
        by_cases hp : IsPosAlt (k + 1) (σ.image lam) <;>
          by_cases hn : IsNegAlt (k + 1) (σ.image lam)
        · exact False.elim (hdisj ⟨hp, hn⟩)
        · have hodd_f : Odd (posAltFacets k lam σ).card := hiff.mpr (Or.inl hp)
          rw [if_pos hp, if_neg hn]
          exact Nat.odd_iff.mp hodd_f
        · have hodd_f : Odd (posAltFacets k lam σ).card := hiff.mpr (Or.inr hn)
          rw [if_neg hp, if_pos hn]
          exact Nat.odd_iff.mp hodd_f
        · have heven_f : ¬ Odd (posAltFacets k lam σ).card := by
            rw [hiff]
            rintro (h | h) <;> contradiction
          rw [if_neg hp, if_neg hn]
          rw [Nat.odd_iff] at heven_f
          omega
      rw [sum_mod_two]
      have hsum_eq : (∑ σ ∈ S, (posAltFacets k lam σ).card % 2) =
          (upperPosAltSimplices m (k + 1) lam).card +
          (upperNegAltSimplices m (k + 1) lam).card := by
        calc
          (∑ σ ∈ S, (posAltFacets k lam σ).card % 2)
              = ∑ σ ∈ S, ((if IsPosAlt (k + 1) (σ.image lam) then 1 else 0) +
                  (if IsNegAlt (k + 1) (σ.image lam) then 1 else 0)) :=
                Finset.sum_congr rfl hterm
          _ = (∑ σ ∈ S, if IsPosAlt (k + 1) (σ.image lam) then 1 else 0) +
              (∑ σ ∈ S, if IsNegAlt (k + 1) (σ.image lam) then 1 else 0) :=
                Finset.sum_add_distrib
          _ = (upperPosAltSimplices m (k + 1) lam).card +
              (upperNegAltSimplices m (k + 1) lam).card := by
                simp only [upperPosAltSimplices, upperNegAltSimplices, S, Finset.card_filter]
      rw [hsum_eq, ← card_lowerPosAlt_eq_upperNegAlt hm lam hodd,
        ← card_posAltSimplices_eq_upper_add_lower hm lam]
    rw [hdouble] at hlhs_odd
    rw [Nat.odd_iff] at hlhs_odd ⊢
    omega

/-- **Discrete Borsuk–Ulam / Tucker Corollary**:
there is no odd labeling of `S_m^n` into `{±1, ..., ±n}` without complementary edges. -/
theorem no_bounded_odd_label {n m : ℕ} (hm : 1 ≤ m) (lam : (Fin (n + 1) → ℤ) → ℤ)
    (hodd : IsOddLabel m n lam)
    (hnc : NoComplementaryEdge m n lam)
    (hb : ∀ v : Fin (n + 1) → ℤ, onGridSphere m v → (lam v).natAbs ≤ n) :
    False := by
  have hodd_card := odd_card_posAltSimplices hm lam hodd hnc
  have hpos_card : 0 < (posAltSimplices m n lam).card := by
    rcases hodd_card with ⟨c, hc⟩
    omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos_card
  simp only [posAltSimplices, sphereSimplices, kuhnSimplices, Finset.mem_filter,
    Finset.mem_powersetCard] at hσ
  rcases hσ with ⟨⟨_, hsph, _⟩, hpos⟩
  have hbound : ∀ z ∈ σ.image lam, z.natAbs ≤ n := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨v, hv, rfl⟩
    exact hb v (hsph v hv)
  have hle : n + 1 ≤ n := card_le_of_posAlt_natAbs_le hpos hbound
  omega

end Impl.Combinatorics.KyFan
