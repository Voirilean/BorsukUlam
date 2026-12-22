import BorsukUlam.Specs.CubeTriangulation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace Impl.CubeTriangulation.Pseudomanifold

open Specs.CubeTriangulation

section Helpers

private lemma equatorSimplices_subset_upperHemi {m k r : ℕ} :
    equatorSimplices m k r ⊆ upperHemiSimplices m k r := by
  intro σ hσ
  simp only [equatorSimplices, upperHemiSimplices, kuhnSimplices, Finset.mem_filter] at hσ ⊢
  refine ⟨hσ.1, fun v hv => ?_, hσ.2.2⟩
  have hv' := hσ.2.1 v hv
  exact ⟨hv'.1, le_of_eq hv'.2.symm⟩

private def natAbsSum {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (v i).natAbs

private lemma coord_eq_of_natAbs_eq {u v : ℤ}
    (hmul : 0 ≤ u * v) (_hdiff : (u - v).natAbs ≤ 1) (heq : u.natAbs = v.natAbs) :
    u = v := by
  rcases mul_nonneg_iff.mp hmul with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega

private lemma natAbs_succ_or_eq_of_le {u v : ℤ}
    (hmul : 0 ≤ u * v) (hdiff : (u - v).natAbs ≤ 1) (hle : u.natAbs ≤ v.natAbs) :
    v.natAbs = u.natAbs ∨ v.natAbs = u.natAbs + 1 := by
  rcases mul_nonneg_iff.mp hmul with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega

private lemma not_natAbs_add_two_le {u v : ℤ}
    (hmul : 0 ≤ u * v) (hdiff : (u - v).natAbs ≤ 1) :
    ¬ (u.natAbs + 2 ≤ v.natAbs) := by
  rcases mul_nonneg_iff.mp hmul with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega

private lemma not_natAbs_add_two_le_symm {u v : ℤ}
    (hmul : 0 ≤ u * v) (hdiff : (u - v).natAbs ≤ 1) :
    ¬ (v.natAbs + 2 ≤ u.natAbs) := by
  rcases mul_nonneg_iff.mp hmul with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega

private lemma eq_of_natAbs_le_and_le {d : ℕ} {u v : Fin d → ℤ}
    (hmul : ∀ i, 0 ≤ u i * v i) (hdiff : ∀ i, (u i - v i).natAbs ≤ 1)
    (h1 : ∀ i, (u i).natAbs ≤ (v i).natAbs) (h2 : ∀ i, (v i).natAbs ≤ (u i).natAbs) :
    u = v := by
  funext i
  exact coord_eq_of_natAbs_eq (hmul i) (hdiff i) (le_antisymm (h1 i) (h2 i))

private lemma natAbsSum_lt_of_coord_le_ne {d : ℕ} {u v : Fin d → ℤ}
    (hmul : ∀ i, 0 ≤ u i * v i) (hdiff : ∀ i, (u i - v i).natAbs ≤ 1)
    (hle : ∀ i, (u i).natAbs ≤ (v i).natAbs) (hne : u ≠ v) :
    natAbsSum u < natAbsSum v := by
  have hex : ∃ i, (u i).natAbs < (v i).natAbs := by
    by_contra h
    push_neg at h
    exact hne (eq_of_natAbs_le_and_le hmul hdiff hle h)
  rcases hex with ⟨i₀, hi₀⟩
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

private lemma coord_le_of_natAbsSum_le {d : ℕ} {σ : Finset (Fin d → ℤ)}
    (hk : IsReflectedKuhn σ) {u v : Fin d → ℤ} (hu : u ∈ σ) (hv : v ∈ σ)
    (hsum : natAbsSum u ≤ natAbsSum v) :
    ∀ i, (u i).natAbs ≤ (v i).natAbs := by
  rcases hk.2.1 u hu v hv with h | h
  · exact h
  · by_cases heq : u = v
    · subst heq; intro i; exact le_rfl
    · exfalso
      have hlt := natAbsSum_lt_of_coord_le_ne (hk.1 v hv u hu) (hk.2.2 v hv u hu) h (Ne.symm heq)
      omega

private lemma natAbsSum_injOn_of_kuhn {d : ℕ} {σ : Finset (Fin d → ℤ)}
    (hk : IsReflectedKuhn σ) : Set.InjOn natAbsSum (σ : Set (Fin d → ℤ)) := by
  intro u hu v hv heq
  have h1 := coord_le_of_natAbsSum_le hk hu hv (le_of_eq heq)
  have h2 := coord_le_of_natAbsSum_le hk hv hu (le_of_eq heq.symm)
  exact eq_of_natAbs_le_and_le (hk.1 u hu v hv) (hk.2.2 u hu v hv) h1 h2

private lemma coord_eq_of_natAbs_eq_kuhn {d : ℕ} {σ : Finset (Fin d → ℤ)}
    (hk : IsReflectedKuhn σ) {u v : Fin d → ℤ} (hu : u ∈ σ) (hv : v ∈ σ) {i : Fin d}
    (heq : (u i).natAbs = (v i).natAbs) : u i = v i :=
  coord_eq_of_natAbs_eq (hk.1 u hu v hv i) (hk.2.2 u hu v hv i) heq

private lemma isReflectedKuhn_insert_iff {d : ℕ} {τ : Finset (Fin d → ℤ)}
    (hk : IsReflectedKuhn τ) {u : Fin d → ℤ} :
    IsReflectedKuhn (insert u τ) ↔
      (∀ v ∈ τ, (∀ i, 0 ≤ u i * v i) ∧
        ((∀ i, (u i).natAbs ≤ (v i).natAbs) ∨ (∀ i, (v i).natAbs ≤ (u i).natAbs)) ∧
        (∀ i, (u i - v i).natAbs ≤ 1)) := by
  constructor
  · intro h v hv
    exact ⟨h.1 u (Finset.mem_insert_self u τ) v (Finset.mem_insert_of_mem hv),
           h.2.1 u (Finset.mem_insert_self u τ) v (Finset.mem_insert_of_mem hv),
           h.2.2 u (Finset.mem_insert_self u τ) v (Finset.mem_insert_of_mem hv)⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy i
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact mul_self_nonneg _
      · exact (h y hy').1 i
      · rw [mul_comm]; exact (h x hx').1 i
      · exact hk.1 x hx' y hy' i
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Or.inl (fun _ => le_rfl)
      · exact (h y hy').2.1
      · rcases (h x hx').2.1 with hle | hle
        · exact Or.inr hle
        · exact Or.inl hle
      · exact hk.2.1 x hx' y hy'
    · intro x hx y hy i
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp
      · exact (h y hy').2.2 i
      · rw [← Int.natAbs_neg, neg_sub]; exact (h x hx').2.2 i
      · exact hk.2.2 x hx' y hy' i

private lemma strictMono_add_le {k : ℕ} {f : Fin (k + 1) → ℕ} (hf : StrictMono f) :
    ∀ i : Fin (k + 1), f 0 + (i : ℕ) ≤ f i := by
  intro i
  refine Fin.induction ?_ ?_ i
  · simp
  · intro j ih
    have hj : f j.castSucc < f j.succ := hf (Fin.castSucc_lt_succ j)
    simp only [Fin.val_succ, Fin.coe_castSucc] at ih ⊢
    omega

private lemma strictMono_trichotomy {k : ℕ} {f : Fin (k + 1) → ℕ} (hf : StrictMono f)
    {x : ℕ} (hx : ∀ i, x ≠ f i) :
    x < f 0 ∨ f (Fin.last k) < x ∨ ∃ j : Fin k, f j.castSucc < x ∧ x < f j.succ := by
  induction k with
  | zero =>
    have h0 := hx 0
    rcases lt_or_gt_of_ne h0 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | succ k ih =>
    have hf' : StrictMono (f ∘ Fin.castSucc) := fun a b hab => hf (Fin.castSucc_lt_castSucc_iff.mpr hab)
    rcases ih hf' (fun i => hx i.castSucc) with hlt | hgt | ⟨j, hj1, hj2⟩
    · exact Or.inl hlt
    · have hlast := hx (Fin.last (k + 1))
      rcases lt_or_gt_of_ne hlast with hlt | hgt'
      · refine Or.inr (Or.inr ⟨Fin.last k, hgt, ?_⟩)
        simpa [Fin.succ_last] using hlt
      · exact Or.inr (Or.inl hgt')
    · exact Or.inr (Or.inr ⟨j.castSucc, hj1, hj2⟩)

private lemma sum_diff_telescope {k : ℕ} {f : Fin (k + 1) → ℕ} (hf : Monotone f) :
    ∑ j : Fin k, (f j.succ - f j.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hf' : Monotone (f ∘ Fin.castSucc) := fun a b hab => hf (Fin.castSucc_le_castSucc_iff.mpr hab)
    have ih' := ih hf'
    have hsucc : ∀ i : Fin k, i.castSucc.succ = i.succ.castSucc := fun i => Fin.ext rfl
    simp only [Function.comp_apply, ← hsucc] at ih'
    rw [ih']
    have h1 : f 0 ≤ f (Fin.last k).castSucc := hf (Fin.zero_le _)
    have h2 : f (Fin.last k).castSucc ≤ f (Fin.last (k + 1)) := by
      rw [← Fin.succ_last]
      exact hf (Fin.castSucc_le_succ _)
    have h0 : (Fin.castSucc 0 : Fin (k + 2)) = 0 := rfl
    have hlast : Fin.last k.succ = Fin.last (k + 1) := rfl
    simp only [Fin.succ_last, h0, hlast] at ih' h1 h2 ⊢
    omega

private lemma natAbsSum_diff_eq_filter_card {d : ℕ} {u v : Fin d → ℤ}
    (hmul : ∀ i, 0 ≤ u i * v i) (hdiff : ∀ i, (u i - v i).natAbs ≤ 1)
    (hle : ∀ i, (u i).natAbs ≤ (v i).natAbs) :
    natAbsSum v = natAbsSum u + (Finset.univ.filter (fun i : Fin d => (u i).natAbs < (v i).natAbs)).card := by
  have hcoord : ∀ i : Fin d, (v i).natAbs = (u i).natAbs +
      if (u i).natAbs < (v i).natAbs then 1 else 0 := by
    intro i
    rcases natAbs_succ_or_eq_of_le (hmul i) (hdiff i) (hle i) with h | h <;>
      split_ifs <;> omega
  unfold natAbsSum
  calc ∑ i : Fin d, (v i).natAbs
      = ∑ i : Fin d, ((u i).natAbs + if (u i).natAbs < (v i).natAbs then 1 else 0) :=
          Finset.sum_congr rfl fun i _ => hcoord i
    _ = (∑ i : Fin d, (u i).natAbs) +
          ∑ i : Fin d, (if (u i).natAbs < (v i).natAbs then 1 else 0) :=
          Finset.sum_add_distrib
    _ = natAbsSum u +
          (Finset.univ.filter (fun i : Fin d => (u i).natAbs < (v i).natAbs)).card := by
          congr 1
          simp [Finset.sum_boole]

private def stepTowardZero (a : ℤ) : ℤ := if 0 ≤ a then a - 1 else a + 1
private def stepAwayFromZero (a : ℤ) : ℤ := if 0 ≤ a then a + 1 else a - 1

private lemma stepTowardZero_natAbs {a : ℤ} (ha : a ≠ 0) :
    (stepTowardZero a).natAbs + 1 = a.natAbs := by
  simp only [stepTowardZero]; split_ifs <;> omega

private lemma stepTowardZero_sub_natAbs {a : ℤ} (_ha : a ≠ 0) :
    (stepTowardZero a - a).natAbs = 1 := by
  simp only [stepTowardZero]; split_ifs <;> omega

private lemma stepTowardZero_mul_nonneg {a : ℤ} (ha : a ≠ 0) :
    0 ≤ stepTowardZero a * a := by
  simp only [stepTowardZero]
  split_ifs with h
  · exact mul_nonneg (by omega) h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private lemma stepTowardZero_nonneg {a : ℤ} (ha : 0 < a) : 0 ≤ stepTowardZero a := by
  simp only [stepTowardZero]; split_ifs <;> omega

private lemma eq_stepTowardZero_of {a u : ℤ} (hne : u ≠ a) (hle : u.natAbs ≤ a.natAbs)
    (hmul : 0 ≤ u * a) (hdiff : (u - a).natAbs ≤ 1) :
    a ≠ 0 ∧ u = stepTowardZero a := by
  rcases mul_nonneg_iff.mp hmul with ⟨hu, ha⟩ | ⟨hu, ha⟩ <;>
    simp only [stepTowardZero] <;> split_ifs <;> constructor <;> omega

private lemma stepAwayFromZero_natAbs {a : ℤ} :
    (stepAwayFromZero a).natAbs = a.natAbs + 1 := by
  simp only [stepAwayFromZero]; split_ifs <;> omega

private lemma stepAwayFromZero_sub_natAbs {a : ℤ} :
    (stepAwayFromZero a - a).natAbs = 1 := by
  simp only [stepAwayFromZero]; split_ifs <;> omega

private lemma stepAwayFromZero_mul_nonneg {a : ℤ} :
    0 ≤ stepAwayFromZero a * a := by
  simp only [stepAwayFromZero]
  split_ifs with h
  · exact mul_nonneg (by omega) h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private lemma stepAwayFromZero_nonneg {a : ℤ} (ha : 0 ≤ a) : 0 ≤ stepAwayFromZero a := by
  simp only [stepAwayFromZero]
  split_ifs
  all_goals omega

private lemma eq_stepAwayFromZero_of {a u : ℤ} (ha : a ≠ 0) (hle : a.natAbs ≤ u.natAbs)
    (hne : u ≠ a) (hmul : 0 ≤ u * a) (hdiff : (u - a).natAbs ≤ 1) :
    u = stepAwayFromZero a := by
  rcases mul_nonneg_iff.mp hmul with ⟨hu, ha'⟩ | ⟨hu, ha'⟩ <;>
    simp only [stepAwayFromZero] <;> split_ifs <;> omega

end Helpers

section ValidExtensions

open Classical in
private noncomputable def validExtensions (m k : ℕ) (τ : Finset (Fin (k + 2) → ℤ)) :
    Finset (Fin (k + 2) → ℤ) :=
  (gridCubeFinset m (k + 2)).filter fun u =>
    u ∉ τ ∧ inUpperHemi m (k + 1) u ∧ IsReflectedKuhn (insert u τ)

private lemma mem_gridCubeFinset_iff {m d : ℕ} {v : Fin d → ℤ} :
    v ∈ gridCubeFinset m d ↔ inGridCube m v := by
  simp only [gridCubeFinset, Fintype.mem_piFinset, Finset.mem_Icc, inGridCube]
  constructor
  · intro h i; have hi := h i; omega
  · intro h i; have hi := h i; omega

open Classical in
private lemma upperCofacets_card_eq_validExtensions_card {m k : ℕ}
    {τ : Finset (Fin (k + 2) → ℤ)}
    (hτ : τ ∈ upperHemiSimplices m (k + 1) k) :
    (upperCofacets m k τ).card = (validExtensions m k τ).card := by
  simp only [upperHemiSimplices, kuhnSimplices, Finset.mem_filter] at hτ
  rcases hτ with ⟨hτ_sub_card, hτ_hemi, _⟩
  rcases Finset.mem_powersetCard.mp hτ_sub_card with ⟨hτ_sub, hτ_card⟩
  symm
  refine Finset.card_bij (fun u _ => insert u τ) ?_ ?_ ?_
  · intro u hu
    simp only [validExtensions, Finset.mem_filter] at hu
    rcases hu with ⟨hu_cube, hu_not, hu_hemi, hu_kuhn⟩
    simp only [upperCofacets, upperHemiSimplices, kuhnSimplices, Finset.mem_filter,
      Finset.mem_powersetCard]
    refine ⟨⟨⟨?_, ?_⟩, ?_, hu_kuhn⟩, Finset.subset_insert u τ⟩
    · exact Finset.insert_subset_iff.mpr ⟨hu_cube, hτ_sub⟩
    · rw [Finset.card_insert_of_not_mem hu_not, hτ_card]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hu_hemi
      · exact hτ_hemi v hv'
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    simp only [validExtensions, Finset.mem_filter] at hu₁ hu₂
    have h1 : u₁ ∈ insert u₂ τ := by
      rw [← heq]
      exact Finset.mem_insert_self u₁ τ
    rcases Finset.mem_insert.mp h1 with h | h
    · exact h
    · exact absurd h hu₁.2.1
  · intro σ hσ
    simp only [upperCofacets, upperHemiSimplices, kuhnSimplices, Finset.mem_filter,
      Finset.mem_powersetCard] at hσ
    rcases hσ with ⟨⟨⟨hσ_sub, hσ_card⟩, hσ_hemi, hσ_kuhn⟩, hτ_sub_σ⟩
    have hsdiff : (σ \ τ).card = 1 := by
      rw [Finset.card_sdiff hτ_sub_σ, hσ_card, hτ_card]
      omega
    rcases Finset.card_eq_one.mp hsdiff with ⟨u, hu_eq⟩
    have hu_sdiff : u ∈ σ \ τ := hu_eq ▸ Finset.mem_singleton_self u
    rcases Finset.mem_sdiff.mp hu_sdiff with ⟨hu_σ, hu_not_τ⟩
    have hσ_eq : insert u τ = σ := by
      ext x
      rw [Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact hu_σ
        · exact hτ_sub_σ hx
      · intro hx
        by_cases hxτ : x ∈ τ
        · exact Or.inr hxτ
        · have hx_sdiff : x ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hx, hxτ⟩
          rw [hu_eq, Finset.mem_singleton] at hx_sdiff
          exact Or.inl hx_sdiff
    refine ⟨u, ?_, hσ_eq⟩
    simp only [validExtensions, Finset.mem_filter]
    refine ⟨hσ_sub hu_σ, hu_not_τ, hσ_hemi u hu_σ, ?_⟩
    rw [hσ_eq]
    exact hσ_kuhn

end ValidExtensions

section ChainAnalysis

private structure SortedSimplex (m k : ℕ) (τ : Finset (Fin (k + 2) → ℤ)) where
  w : Fin (k + 1) → (Fin (k + 2) → ℤ)
  mem : ∀ i, w i ∈ τ
  strictMono_sum : StrictMono (fun i => natAbsSum (w i))
  image_eq : Finset.univ.image w = τ
  kuhn : IsReflectedKuhn τ
  hemi : ∀ v ∈ τ, inUpperHemi m (k + 1) v

private noncomputable def mkSortedSimplex {m k : ℕ} {τ : Finset (Fin (k + 2) → ℤ)}
    (hτ : τ ∈ upperHemiSimplices m (k + 1) k) : SortedSimplex m k τ := by
  classical
  have hτ' := hτ
  simp only [upperHemiSimplices, kuhnSimplices, Finset.mem_filter,
    Finset.mem_powersetCard] at hτ'
  rcases hτ' with ⟨⟨_, hcard⟩, hhemi, hkuhn⟩
  let S : Finset ℕ := τ.image natAbsSum
  have hS : S.card = k + 1 := by
    rw [Finset.card_image_of_injOn (natAbsSum_injOn_of_kuhn hkuhn), hcard]
  let s : Fin (k + 1) ↪o ℕ := S.orderEmbOfFin hS
  have hs_mem : ∀ i, s i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS i
  let w : Fin (k + 1) → (Fin (k + 2) → ℤ) := fun i =>
    Classical.choose (Finset.mem_image.mp (hs_mem i))
  have hw_mem : ∀ i, w i ∈ τ := fun i =>
    (Classical.choose_spec (Finset.mem_image.mp (hs_mem i))).1
  have hw_sum : ∀ i, natAbsSum (w i) = s i := fun i =>
    (Classical.choose_spec (Finset.mem_image.mp (hs_mem i))).2
  have hw_strict : StrictMono (fun i => natAbsSum (w i)) := by
    intro i j hij
    dsimp only
    rw [hw_sum i, hw_sum j]
    exact s.strictMono hij
  have hw_inj : Function.Injective w := by
    intro i j hij
    have heq : natAbsSum (w i) = natAbsSum (w j) := congrArg natAbsSum hij
    exact hw_strict.injective heq
  have hw_img : Finset.univ.image w = τ := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact hw_mem i
    · rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin, hcard]
  exact ⟨w, hw_mem, hw_strict, hw_img, hkuhn, hhemi⟩

private lemma SortedSimplex.coord_le {m k : ℕ} {τ : Finset (Fin (k + 2) → ℤ)}
    (S : SortedSimplex m k τ) {i j : Fin (k + 1)} (hij : i ≤ j) (c : Fin (k + 2)) :
    (S.w i c).natAbs ≤ (S.w j c).natAbs :=
  coord_le_of_natAbsSum_le S.kuhn (S.mem i) (S.mem j) (S.strictMono_sum.monotone hij) c

private lemma SortedSimplex.mem_iff {m k : ℕ} {τ : Finset (Fin (k + 2) → ℤ)}
    (S : SortedSimplex m k τ) {v : Fin (k + 2) → ℤ} :
    v ∈ τ ↔ ∃ i, S.w i = v := by
  constructor
  · intro hv
    rw [← S.image_eq] at hv
    simpa using hv
  · rintro ⟨i, rfl⟩
    exact S.mem i

private lemma SortedSimplex.eq_of_const_coord {m k : ℕ} {τ : Finset (Fin (k + 2) → ℤ)}
    (S : SortedSimplex m k τ) {c : Fin (k + 2)}
    (hconst : (S.w (Fin.last k) c).natAbs = (S.w 0 c).natAbs) (i : Fin (k + 1)) :
    S.w i c = S.w 0 c := by
  have h1 : (S.w 0 c).natAbs ≤ (S.w i c).natAbs := S.coord_le (Fin.zero_le i) c
  have h2 : (S.w i c).natAbs ≤ (S.w (Fin.last k) c).natAbs := S.coord_le (Fin.le_last i) c
  exact coord_eq_of_natAbs_eq_kuhn S.kuhn (S.mem i) (S.mem 0) (by omega)

private lemma SortedSimplex.validExt_dichotomy {m k : ℕ} {τ : Finset (Fin (k + 2) → ℤ)}
    (S : SortedSimplex m k τ) {u : Fin (k + 2) → ℤ} (hu : u ∈ validExtensions m k τ) :
    natAbsSum u < natAbsSum (S.w 0) ∨
      natAbsSum (S.w (Fin.last k)) < natAbsSum u ∨
      ∃ j : Fin k, natAbsSum (S.w j.castSucc) < natAbsSum u ∧ natAbsSum u < natAbsSum (S.w j.succ) := by
  simp only [validExtensions, Finset.mem_filter] at hu
  rcases hu with ⟨_, hu_not, _, hu_kuhn⟩
  refine strictMono_trichotomy S.strictMono_sum ?_
  intro i heq
  have hinj := natAbsSum_injOn_of_kuhn hu_kuhn
  have hu_eq : u = S.w i := hinj (Finset.mem_coe.mpr (Finset.mem_insert_self u τ))
    (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (S.mem i))) heq
  exact hu_not (hu_eq ▸ S.mem i)

private lemma SortedSimplex.mem_validExtensions_iff {m k : ℕ} {τ : Finset (Fin (k + 2) → ℤ)}
    (S : SortedSimplex m k τ) {u : Fin (k + 2) → ℤ} :
    u ∈ validExtensions m k τ ↔
      inGridCube m u ∧ u ∉ τ ∧ inUpperHemi m (k + 1) u ∧
      (∀ i, (∀ c, 0 ≤ u c * S.w i c) ∧
        ((∀ c, (u c).natAbs ≤ (S.w i c).natAbs) ∨ (∀ c, (S.w i c).natAbs ≤ (u c).natAbs)) ∧
        (∀ c, (u c - S.w i c).natAbs ≤ 1)) := by
  simp only [validExtensions, Finset.mem_filter, mem_gridCubeFinset_iff]
  rw [isReflectedKuhn_insert_iff S.kuhn]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun i => h4 (S.w i) (S.mem i)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun v hv => ?_⟩
    rcases S.mem_iff.mp hv with ⟨i, rfl⟩
    exact h4 i

end ChainAnalysis

section CaseDeltaFull

private lemma card_validExtensions_of_delta_eq_succ {m k : ℕ} (hm : 1 ≤ m)
    {τ : Finset (Fin (k + 2) → ℤ)} (S : SortedSimplex m k τ)
    (i₀ : Fin (k + 2)) (hi₀ : (S.w 0 i₀).natAbs = m)
    (hdelta : (Finset.univ.filter (fun c : Fin (k + 2) => (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs)).card = k + 1) :
    τ ∉ equatorSimplices m (k + 1) k ∧ (validExtensions m k τ).card = 2 := by
  classical
  let Δ := Finset.univ.filter (fun c : Fin (k + 2) => (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs)
  have hi₀_not_Δ : i₀ ∉ Δ := by
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have hle := (S.hemi (S.w (Fin.last k)) (S.mem (Fin.last k))).1.1 i₀
    omega
  have hΔ_eq_erase : Δ = Finset.univ.erase i₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      exact Finset.mem_erase.mpr ⟨fun h => hi₀_not_Δ (h ▸ hc), Finset.mem_univ c⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, hdelta]
      omega
  have hnot_eq : τ ∉ equatorSimplices m (k + 1) k := by
    intro heq
    simp only [equatorSimplices, kuhnSimplices, Finset.mem_filter] at heq
    have hlast0 : ∀ i, S.w i (Fin.last (k + 1)) = 0 := fun i => (heq.2.1 (S.w i) (S.mem i)).2
    have hlast_not_Δ : Fin.last (k + 1) ∉ Δ := by
      simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, hlast0, Int.natAbs_zero, lt_self_iff_false, not_false_eq_true]
    rw [hΔ_eq_erase, Finset.mem_erase] at hlast_not_Δ
    push_neg at hlast_not_Δ
    have hlast_eq : Fin.last (k + 1) = i₀ := by
      by_contra hne
      exact absurd (Finset.mem_univ _) (hlast_not_Δ hne)
    have hm0 := hlast0 0
    rw [hlast_eq] at hm0
    rw [hm0, Int.natAbs_zero] at hi₀
    omega
  refine ⟨hnot_eq, ?_⟩
  have hsum_last : natAbsSum (S.w (Fin.last k)) = natAbsSum (S.w 0) + (k + 1) := by
    rw [natAbsSum_diff_eq_filter_card (S.kuhn.1 (S.w 0) (S.mem 0) (S.w (Fin.last k)) (S.mem (Fin.last k)))
      (S.kuhn.2.2 (S.w 0) (S.mem 0) (S.w (Fin.last k)) (S.mem (Fin.last k)))
      (fun c => S.coord_le (Fin.zero_le (Fin.last k)) c)]
    exact congrArg (natAbsSum (S.w 0) + ·) hdelta
  -- Each step d j ≥ 1 and sum d j = k + 1, so unique j₀ with d j₀ = 2
  let d : Fin k → ℕ := fun j => natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc)
  have hd_pos : ∀ j, 1 ≤ d j := by
    intro j
    have hlt := S.strictMono_sum (Fin.castSucc_lt_succ j)
    dsimp only [d] at *
    omega
  have hd_sum : ∑ j : Fin k, d j = k + 1 := by
    change ∑ j : Fin k, (natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc)) = k + 1
    rw [sum_diff_telescope S.strictMono_sum.monotone, hsum_last]
    omega
  have hex_j₀ : ∃ j₀ : Fin k, d j₀ = 2 ∧ ∀ j ≠ j₀, d j = 1 := by
    have hsum_sub : k + ∑ j : Fin k, (d j - 1) = k + 1 := by
      calc k + ∑ j : Fin k, (d j - 1)
          = ∑ _j : Fin k, 1 + ∑ j : Fin k, (d j - 1) := by simp
        _ = ∑ j : Fin k, (1 + (d j - 1)) := by rw [← Finset.sum_add_distrib]
        _ = ∑ j : Fin k, d j := Finset.sum_congr rfl fun j _ => by have := hd_pos j; omega
        _ = k + 1 := hd_sum
    have hsum1 : ∑ j : Fin k, (d j - 1) = 1 := by omega
    have hne0 : ∃ j₀ : Fin k, d j₀ - 1 ≠ 0 := by
      by_contra h
      push_neg at h
      have h0 : ∑ j : Fin k, (d j - 1) = 0 := Finset.sum_eq_zero fun j _ => h j
      omega
    rcases hne0 with ⟨j₀, hj₀⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => d j - 1) (Finset.mem_univ j₀)
    rw [hsum1] at hsplit
    have hge1 : 1 ≤ d j₀ - 1 := Nat.pos_of_ne_zero hj₀
    have hj₀_pos := hd_pos j₀
    dsimp only at hsplit
    have hj₀_eq : d j₀ = 2 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase j₀, (d j - 1) = 0 := by omega
    refine ⟨j₀, hj₀_eq, fun j hne => ?_⟩
    have h0 := Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    have := hd_pos j
    omega
  rcases hex_j₀ with ⟨j₀, hj₀_eq, hj₀_uniq⟩
  have hsum_j₀ : natAbsSum (S.w j₀.succ) = natAbsSum (S.w j₀.castSucc) + 2 := by
    have hlt := S.strictMono_sum (Fin.castSucc_lt_succ j₀)
    have : d j₀ = natAbsSum (S.w j₀.succ) - natAbsSum (S.w j₀.castSucc) := rfl
    omega
  -- Coordinates incrementing at step j₀
  let Δ₀ := Finset.univ.filter (fun c : Fin (k + 2) =>
    (S.w j₀.castSucc c).natAbs < (S.w j₀.succ c).natAbs)
  have hΔ₀_card : Δ₀.card = 2 := by
    have h := natAbsSum_diff_eq_filter_card
      (S.kuhn.1 (S.w j₀.castSucc) (S.mem j₀.castSucc) (S.w j₀.succ) (S.mem j₀.succ))
      (S.kuhn.2.2 (S.w j₀.castSucc) (S.mem j₀.castSucc) (S.w j₀.succ) (S.mem j₀.succ))
      (fun c => S.coord_le (Fin.castSucc_le_succ j₀) c)
    change natAbsSum (S.w j₀.succ) = natAbsSum (S.w j₀.castSucc) + Δ₀.card at h
    omega
  rcases Finset.card_eq_two.mp hΔ₀_card with ⟨p, q, hpq, hΔ₀_eq⟩
  let u_p : Fin (k + 2) → ℤ := Function.update (S.w j₀.castSucc) p (S.w j₀.succ p)
  let u_q : Fin (k + 2) → ℤ := Function.update (S.w j₀.castSucc) q (S.w j₀.succ q)
  have hp_mem : p ∈ Δ₀ := hΔ₀_eq ▸ Finset.mem_insert_self p {q}
  have hq_mem : q ∈ Δ₀ := hΔ₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hp_lt : (S.w j₀.castSucc p).natAbs < (S.w j₀.succ p).natAbs := (Finset.mem_filter.mp hp_mem).2
  have hq_lt : (S.w j₀.castSucc q).natAbs < (S.w j₀.succ q).natAbs := (Finset.mem_filter.mp hq_mem).2
  have h_between_valid : ∀ r ∈ ({p, q} : Finset (Fin (k + 2))),
      Function.update (S.w j₀.castSucc) r (S.w j₀.succ r) ∈ validExtensions m k τ := by
    intro r hr
    have hr_Δ₀ : r ∈ Δ₀ := hΔ₀_eq ▸ hr
    have hr_lt : (S.w j₀.castSucc r).natAbs < (S.w j₀.succ r).natAbs := (Finset.mem_filter.mp hr_Δ₀).2
    let u := Function.update (S.w j₀.castSucc) r (S.w j₀.succ r)
    have hu_sum : natAbsSum u = natAbsSum (S.w j₀.castSucc) + 1 := by
      have hr_succ : (S.w j₀.succ r).natAbs = (S.w j₀.castSucc r).natAbs + 1 := by
        rcases natAbs_succ_or_eq_of_le
          (S.kuhn.1 _ (S.mem j₀.castSucc) _ (S.mem j₀.succ) r)
          (S.kuhn.2.2 _ (S.mem j₀.castSucc) _ (S.mem j₀.succ) r)
          (S.coord_le (Fin.castSucc_le_succ j₀) r) with h | h
        · omega
        · exact h
      have hsum_upd : ∀ c : Fin (k + 2), (u c).natAbs =
          (S.w j₀.castSucc c).natAbs + if c = r then 1 else 0 := by
        intro c
        by_cases hc : c = r
        · subst hc; simp [u, hr_succ]
        · simp [u, hc]
      unfold natAbsSum
      simp_rw [hsum_upd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hu_not : u ∉ τ := by
      intro hu_mem
      rcases S.mem_iff.mp hu_mem with ⟨i, hi⟩
      have heq_sum : natAbsSum (S.w i) = natAbsSum (S.w j₀.castSucc) + 1 := hi ▸ hu_sum
      rcases lt_trichotomy i j₀.castSucc with hlt | heq | hgt
      · have h1 := S.strictMono_sum hlt; dsimp only at h1; omega
      · subst heq; omega
      · have hle : j₀.succ ≤ i := hgt
        have h1 := S.strictMono_sum.monotone hle
        omega
    have hu_cube : inGridCube m u := by
      intro c
      by_cases hc : c = r
      · subst hc; simp only [u, Function.update_self]
        exact (S.hemi _ (S.mem j₀.succ)).1.1 c
      · simp only [u, Function.update_of_ne hc]
        exact (S.hemi _ (S.mem j₀.castSucc)).1.1 c
    have hu_hemi : inUpperHemi m (k + 1) u := by
      refine ⟨⟨hu_cube, ?_⟩, ?_⟩
      · have hi₀_eq : S.w j₀.castSucc i₀ = S.w 0 i₀ :=
          S.eq_of_const_coord (by
            have hle1 := S.coord_le (Fin.zero_le (Fin.last k)) i₀
            have hle2 := (S.hemi _ (S.mem (Fin.last k))).1.1 i₀
            omega) j₀.castSucc
        have hi₀_ne_r : i₀ ≠ r := by
          intro h
          subst h
          have hle1 := S.coord_le (Fin.zero_le j₀.castSucc) i₀
          have hle2 := (S.hemi _ (S.mem j₀.succ)).1.1 i₀
          omega
        refine ⟨i₀, ?_⟩
        simp only [u, Function.update_of_ne hi₀_ne_r, hi₀_eq, hi₀]
      · by_cases hc : Fin.last (k + 1) = r
        · simp only [u, hc, Function.update_self]
          rw [← hc]
          exact (S.hemi _ (S.mem j₀.succ)).2
        · simp only [u, Function.update_of_ne hc]
          exact (S.hemi _ (S.mem j₀.castSucc)).2
    rw [S.mem_validExtensions_iff]
    refine ⟨hu_cube, hu_not, hu_hemi, fun i => ?_⟩
    have hmul_c : ∀ c, 0 ≤ u c * S.w i c := by
      intro c
      by_cases hc : c = r
      · subst hc; simp only [u, Function.update_self]
        exact S.kuhn.1 _ (S.mem j₀.succ) _ (S.mem i) c
      · simp only [u, Function.update_of_ne hc]
        exact S.kuhn.1 _ (S.mem j₀.castSucc) _ (S.mem i) c
    have hdiff_c : ∀ c, (u c - S.w i c).natAbs ≤ 1 := by
      intro c
      by_cases hc : c = r
      · subst hc; simp only [u, Function.update_self]
        exact S.kuhn.2.2 _ (S.mem j₀.succ) _ (S.mem i) c
      · simp only [u, Function.update_of_ne hc]
        exact S.kuhn.2.2 _ (S.mem j₀.castSucc) _ (S.mem i) c
    have hchain_c : (∀ c, (u c).natAbs ≤ (S.w i c).natAbs) ∨ (∀ c, (S.w i c).natAbs ≤ (u c).natAbs) := by
      rcases le_or_gt i j₀.castSucc with hle | hgt
      · right; intro c
        by_cases hc : c = r
        · subst hc; simp only [u, Function.update_self]
          exact le_trans (S.coord_le hle c) (le_of_lt hr_lt)
        · simp only [u, Function.update_of_ne hc]
          exact S.coord_le hle c
      · left; intro c
        have hle' : j₀.succ ≤ i := hgt
        by_cases hc : c = r
        · subst hc; simp only [u, Function.update_self]
          exact S.coord_le hle' c
        · simp only [u, Function.update_of_ne hc]
          exact le_trans (S.coord_le (Fin.castSucc_le_succ j₀) c) (S.coord_le hle' c)
    exact ⟨hmul_c, hchain_c, hdiff_c⟩
  have hu_p_mem : u_p ∈ validExtensions m k τ := h_between_valid p (Finset.mem_insert_self p {q})
  have hu_q_mem : u_q ∈ validExtensions m k τ := h_between_valid q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  have hup_ne_uq : u_p ≠ u_q := by
    intro h
    have hp_val := congrFun h p
    simp only [u_p, u_q, Function.update_self, Function.update_of_ne hpq] at hp_val
    have := congrArg Int.natAbs hp_val
    omega
  have hvalid_eq : validExtensions m k τ = {u_p, u_q} := by
    apply Finset.Subset.antisymm
    · intro u hu
      have hu_orig := hu
      rw [S.mem_validExtensions_iff] at hu
      rcases hu with ⟨hu_cube, _, hu_hemi, hu_rel⟩
      rcases S.validExt_dichotomy hu_orig with hlow | hhigh | ⟨j, hj1, hj2⟩
      · -- Below w 0 is impossible
        exfalso
        have hle0 : ∀ c, (u c).natAbs ≤ (S.w 0 c).natAbs := by
          rcases (hu_rel 0).2.1 with h | h
          · exact h
          · exfalso
            have hsum_le : natAbsSum (S.w 0) ≤ natAbsSum u := Finset.sum_le_sum fun c _ => h c
            omega
        have hui₀ : (u i₀).natAbs = m := by
          by_contra hne
          have hlt_i₀ : (u i₀).natAbs < m := lt_of_le_of_ne (hu_cube i₀) hne
          rcases hu_hemi.1.2 with ⟨c, hc⟩
          by_cases hci₀ : c = i₀
          · subst hci₀; omega
          · have hcΔ : c ∈ Δ := hΔ_eq_erase ▸ Finset.mem_erase.mpr ⟨hci₀, Finset.mem_univ c⟩
            have hlt_c : (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs := (Finset.mem_filter.mp hcΔ).2
            have hle_last := (S.hemi _ (S.mem (Fin.last k))).1.1 c
            have huc := hle0 c
            omega
        have hex : ∃ c, (u c).natAbs < (S.w 0 c).natAbs := by
          by_contra h
          push_neg at h
          have hsum_le : natAbsSum (S.w 0) ≤ natAbsSum u := Finset.sum_le_sum fun c _ => h c
          omega
        rcases hex with ⟨c, hc⟩
        have hci₀ : c ≠ i₀ := by
          intro heq; subst heq; omega
        have hcΔ : c ∈ Δ := hΔ_eq_erase ▸ Finset.mem_erase.mpr ⟨hci₀, Finset.mem_univ c⟩
        have hlt_c : (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs := (Finset.mem_filter.mp hcΔ).2
        exact not_natAbs_add_two_le ((hu_rel (Fin.last k)).1 c) ((hu_rel (Fin.last k)).2.2 c) (by omega)
      · -- Above w (Fin.last k) is impossible
        exfalso
        have hle_last : ∀ c, (S.w (Fin.last k) c).natAbs ≤ (u c).natAbs := by
          rcases (hu_rel (Fin.last k)).2.1 with h | h
          · exfalso
            have hsum_le : natAbsSum u ≤ natAbsSum (S.w (Fin.last k)) := Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c)
            omega
          · exact h
        have hex : ∃ c, (S.w (Fin.last k) c).natAbs < (u c).natAbs := by
          by_contra h
          push_neg at h
          have hsum_le : natAbsSum u ≤ natAbsSum (S.w (Fin.last k)) := Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c)
          omega
        rcases hex with ⟨c, hc⟩
        have hi₀_last : (S.w (Fin.last k) i₀).natAbs = m := by
          have h1 := S.coord_le (Fin.zero_le (Fin.last k)) i₀
          have h2 := (S.hemi _ (S.mem (Fin.last k))).1.1 i₀
          omega
        have hci₀ : c ≠ i₀ := by
          intro heq; rw [heq] at hc; have := hu_cube i₀; omega
        have hcΔ : c ∈ Δ := hΔ_eq_erase ▸ Finset.mem_erase.mpr ⟨hci₀, Finset.mem_univ c⟩
        have hlt_c : (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs := (Finset.mem_filter.mp hcΔ).2
        exact not_natAbs_add_two_le_symm ((hu_rel 0).1 c) ((hu_rel 0).2.2 c) (Nat.le_trans (Nat.succ_le_succ hlt_c) hc)
      · -- Between j.castSucc and j.succ
        have hj_eq : j = j₀ := by
          by_contra hne
          have hdiff1 := hj₀_uniq j hne
          have hlt1 := S.strictMono_sum (Fin.castSucc_lt_succ j)
          have hd_eq : d j = natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc) := rfl
          dsimp only at hlt1
          omega
        rw [hj_eq] at hj1 hj2
        have hle1 : ∀ c, (S.w j₀.castSucc c).natAbs ≤ (u c).natAbs := by
          rcases (hu_rel j₀.castSucc).2.1 with h | h
          · exfalso; have := Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c); change natAbsSum u ≤ natAbsSum (S.w j₀.castSucc) at this; omega
          · exact h
        have hle2 : ∀ c, (u c).natAbs ≤ (S.w j₀.succ c).natAbs := by
          rcases (hu_rel j₀.succ).2.1 with h | h
          · exact h
          · exfalso; have := Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c); change natAbsSum (S.w j₀.succ) ≤ natAbsSum u at this; omega
        have hsum_u : natAbsSum u = natAbsSum (S.w j₀.castSucc) + 1 := by omega
        have hex_lt : ∃ r, (S.w j₀.castSucc r).natAbs < (u r).natAbs := by
          by_contra h; push_neg at h
          have := Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c)
          change natAbsSum u ≤ natAbsSum (S.w j₀.castSucc) at this
          omega
        rcases hex_lt with ⟨r, hr_lt⟩
        have hr_Δ₀ : r ∈ Δ₀ := by
          simp only [Δ₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact lt_of_lt_of_le hr_lt (hle2 r)
        have huniq_r : ∀ c ≠ r, (u c).natAbs = (S.w j₀.castSucc c).natAbs := by
          intro c hcr
          by_contra hne
          have hlt_c : (S.w j₀.castSucc c).natAbs < (u c).natAbs := lt_of_le_of_ne (hle1 c) (Ne.symm hne)
          have hsum_ge : natAbsSum (S.w j₀.castSucc) + 2 ≤ natAbsSum u := by
            have hadd : ∀ x : Fin (k + 2), (S.w j₀.castSucc x).natAbs +
                (if x = r then 1 else 0) + (if x = c then 1 else 0) ≤ (u x).natAbs := by
              intro x
              by_cases hxr : x = r <;> by_cases hxc : x = c
              · subst hxr; exact absurd hxc.symm hcr
              · subst hxr; simp only [if_true, if_neg hxc]; omega
              · subst hxc; simp only [if_neg hxr, if_true]; omega
              · simp only [if_neg hxr, if_neg hxc]; exact hle1 x
            have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hadd x)
            simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
            exact hs
          omega
        have hu_eq_upd : u = Function.update (S.w j₀.castSucc) r (S.w j₀.succ r) := by
          funext c
          by_cases hcr : c = r
          · subst hcr
            simp only [Function.update_self]
            have hur_eq : (u c).natAbs = (S.w j₀.succ c).natAbs := by
              have h1 := hle2 c
              rcases natAbs_succ_or_eq_of_le
                (S.kuhn.1 _ (S.mem j₀.castSucc) _ (S.mem j₀.succ) c)
                (S.kuhn.2.2 _ (S.mem j₀.castSucc) _ (S.mem j₀.succ) c)
                (S.coord_le (Fin.castSucc_le_succ j₀) c) with h | h
              · omega
              · omega
            exact coord_eq_of_natAbs_eq ((hu_rel j₀.succ).1 c) ((hu_rel j₀.succ).2.2 c) hur_eq
          · simp only [Function.update_of_ne hcr]
            exact coord_eq_of_natAbs_eq ((hu_rel j₀.castSucc).1 c) ((hu_rel j₀.castSucc).2.2 c) (huniq_r c hcr)
        rw [hΔ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hr_Δ₀
        rcases hr_Δ₀ with rfl | rfl
        · rw [hu_eq_upd]; exact Finset.mem_insert_self u_p {u_q}
        · rw [hu_eq_upd]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u_q)
    · intro u hu
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hu_p_mem
      · exact hu_q_mem
  rw [hvalid_eq, Finset.card_pair hup_ne_uq]

end CaseDeltaFull

section CaseDeltaMissing

private lemma card_validExtensions_of_delta_eq {m k : ℕ} (hm : 1 ≤ m)
    {τ : Finset (Fin (k + 2) → ℤ)} (S : SortedSimplex m k τ)
    (i₀ : Fin (k + 2)) (hi₀ : (S.w 0 i₀).natAbs = m)
    (hdelta : (Finset.univ.filter (fun c : Fin (k + 2) => (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs)).card = k) :
    (τ ∈ equatorSimplices m (k + 1) k → (validExtensions m k τ).card = 1) ∧
    (τ ∉ equatorSimplices m (k + 1) k → (validExtensions m k τ).card = 2) := by
  classical
  let Δ := Finset.univ.filter (fun c : Fin (k + 2) => (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs)
  have hi₀_not_Δ : i₀ ∉ Δ := by
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have hle := (S.hemi _ (S.mem (Fin.last k))).1.1 i₀
    omega
  have hcomp_card : ((Finset.univ \ Δ).erase i₀).card = 1 := by
    have hΔ_sub : Δ ⊆ Finset.univ := Finset.filter_subset _ _
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀_not_Δ⟩),
      Finset.card_sdiff hΔ_sub, Finset.card_fin, hdelta]
    omega
  rcases Finset.card_eq_one.mp hcomp_card with ⟨c₀, hc₀_eq⟩
  have hc₀_mem : c₀ ∈ (Finset.univ \ Δ).erase i₀ := hc₀_eq ▸ Finset.mem_singleton_self c₀
  have hc₀_ne_i₀ : c₀ ≠ i₀ := (Finset.mem_erase.mp hc₀_mem).1
  have hc₀_not_Δ : c₀ ∉ Δ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hc₀_mem).2).2
  have hcomp_eq : Finset.univ \ Δ = {i₀, c₀} := by
    ext x
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxi : x = i₀
      · exact Or.inl hxi
      · have hx' : x ∈ (Finset.univ \ Δ).erase i₀ := Finset.mem_erase.mpr ⟨hxi, hx⟩
        rw [hc₀_eq, Finset.mem_singleton] at hx'
        exact Or.inr hx'
    · rintro (h | h)
      · rw [h]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀_not_Δ⟩
      · rw [h]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ c₀, hc₀_not_Δ⟩
  have hconst_i₀ : ∀ i, S.w i i₀ = S.w 0 i₀ :=
    S.eq_of_const_coord (by
      have h1 := S.coord_le (Fin.zero_le (Fin.last k)) i₀
      have h2 := (S.hemi _ (S.mem (Fin.last k))).1.1 i₀
      omega)
  have hconst_c₀ : ∀ i, S.w i c₀ = S.w 0 c₀ := by
    apply S.eq_of_const_coord
    have h1 := S.coord_le (Fin.zero_le (Fin.last k)) c₀
    have h2 : ¬ ((S.w 0 c₀).natAbs < (S.w (Fin.last k) c₀).natAbs) := by
      simpa [Δ] using hc₀_not_Δ
    omega
  have hsum_last : natAbsSum (S.w (Fin.last k)) = natAbsSum (S.w 0) + k := by
    rw [natAbsSum_diff_eq_filter_card (S.kuhn.1 (S.w 0) (S.mem 0) (S.w (Fin.last k)) (S.mem (Fin.last k)))
      (S.kuhn.2.2 (S.w 0) (S.mem 0) (S.w (Fin.last k)) (S.mem (Fin.last k)))
      (fun c => S.coord_le (Fin.zero_le (Fin.last k)) c)]
    exact congrArg (natAbsSum (S.w 0) + ·) hdelta
  have hstep_one : ∀ j : Fin k, natAbsSum (S.w j.succ) = natAbsSum (S.w j.castSucc) + 1 := by
    have hpos : ∀ j : Fin k, 1 ≤ natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc) := fun j => by
      have h1 := S.strictMono_sum (Fin.castSucc_lt_succ j)
      dsimp only at h1
      omega
    have hsum_sub : ∑ j : Fin k, (natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc) - 1) = 0 := by
      have htot : k + ∑ j : Fin k, (natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc) - 1) =
          ∑ j : Fin k, (natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc)) := by
        calc k + ∑ j : Fin k, (natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc) - 1)
            = ∑ _j : Fin k, 1 + ∑ j : Fin k, (natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc) - 1) := by simp
          _ = ∑ j : Fin k, (1 + (natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc) - 1)) := by
              rw [← Finset.sum_add_distrib]
          _ = ∑ j : Fin k, (natAbsSum (S.w j.succ) - natAbsSum (S.w j.castSucc)) :=
              Finset.sum_congr rfl fun j _ => by have := hpos j; omega
      rw [sum_diff_telescope S.strictMono_sum.monotone, hsum_last] at htot
      omega
    intro j
    have hj0 := Finset.sum_eq_zero_iff.mp hsum_sub j (Finset.mem_univ j)
    have := hpos j
    omega
  -- Helper: no u ∈ validExtensions can lie strictly between consecutive w j
  have hno_between : ∀ u ∈ validExtensions m k τ,
      natAbsSum u < natAbsSum (S.w 0) ∨ natAbsSum (S.w (Fin.last k)) < natAbsSum u := by
    intro u hu
    rcases S.validExt_dichotomy hu with h | h | ⟨j, hj1, hj2⟩
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; have := hstep_one j; omega
  -- Helper: every u ∈ validExtensions agrees with w 0 (if below) or w (last k) (if above) on Δ
  have hu_below_Δ : ∀ {u : Fin (k + 2) → ℤ}, u ∈ validExtensions m k τ →
      natAbsSum u < natAbsSum (S.w 0) →
      (∀ c, (u c).natAbs ≤ (S.w 0 c).natAbs) ∧ (∀ c ∈ Δ, u c = S.w 0 c) := by
    intro u hu hlow
    have hu' := hu
    rw [S.mem_validExtensions_iff] at hu'
    rcases hu' with ⟨_, _, _, hu_rel⟩
    have hle : ∀ c, (u c).natAbs ≤ (S.w 0 c).natAbs := by
      rcases (hu_rel 0).2.1 with h | h
      · exact h
      · exfalso; have := Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c); change natAbsSum (S.w 0) ≤ natAbsSum u at this; omega
    refine ⟨hle, fun c hc => ?_⟩
    have hc_lt : (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs := (Finset.mem_filter.mp hc).2
    have heq_abs : (u c).natAbs = (S.w 0 c).natAbs := by
      by_contra hne
      have hlt : (u c).natAbs < (S.w 0 c).natAbs := lt_of_le_of_ne (hle c) hne
      exact not_natAbs_add_two_le ((hu_rel (Fin.last k)).1 c) ((hu_rel (Fin.last k)).2.2 c) (by omega)
    exact coord_eq_of_natAbs_eq ((hu_rel 0).1 c) ((hu_rel 0).2.2 c) heq_abs
  have hu_above_Δ : ∀ {u : Fin (k + 2) → ℤ}, u ∈ validExtensions m k τ →
      natAbsSum (S.w (Fin.last k)) < natAbsSum u →
      (∀ c, (S.w (Fin.last k) c).natAbs ≤ (u c).natAbs) ∧ (∀ c ∈ Δ, u c = S.w (Fin.last k) c) ∧
      u i₀ = S.w (Fin.last k) i₀ := by
    intro u hu hhigh
    have hu' := hu
    rw [S.mem_validExtensions_iff] at hu'
    rcases hu' with ⟨hu_cube, _, _, hu_rel⟩
    have hle : ∀ c, (S.w (Fin.last k) c).natAbs ≤ (u c).natAbs := by
      rcases (hu_rel (Fin.last k)).2.1 with h | h
      · exfalso; have := Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c); change natAbsSum u ≤ natAbsSum (S.w (Fin.last k)) at this; omega
      · exact h
    have hi₀_last : (S.w (Fin.last k) i₀).natAbs = m := by rw [hconst_i₀, hi₀]
    have hui₀ : u i₀ = S.w (Fin.last k) i₀ := by
      have h1 := hle i₀
      have h2 := hu_cube i₀
      exact coord_eq_of_natAbs_eq ((hu_rel (Fin.last k)).1 i₀) ((hu_rel (Fin.last k)).2.2 i₀) (by omega)
    refine ⟨hle, fun c hc => ?_, hui₀⟩
    have hc_lt : (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs := (Finset.mem_filter.mp hc).2
    have heq_abs : (u c).natAbs = (S.w (Fin.last k) c).natAbs := by
      by_contra hne
      have hlt : (S.w (Fin.last k) c).natAbs < (u c).natAbs := lt_of_le_of_ne (hle c) (Ne.symm hne)
      exact not_natAbs_add_two_le_symm ((hu_rel 0).1 c) ((hu_rel 0).2.2 c) (Nat.le_trans (Nat.succ_le_succ hc_lt) hlt)
    exact coord_eq_of_natAbs_eq ((hu_rel (Fin.last k)).1 c) ((hu_rel (Fin.last k)).2.2 c) heq_abs
  -- Helper: lowering w 0 at coordinate p ∈ {i₀, c₀} when w 0 p ≠ 0 and the other coordinate has natAbs = m
  have hlower_valid : ∀ (p q : Fin (k + 2)), p ≠ q → p ∈ ({i₀, c₀} : Finset (Fin (k + 2))) →
      (S.w 0 p).natAbs ≠ 0 → (S.w 0 q).natAbs = m →
      (∀ i, S.w i p = S.w 0 p) →
      Function.update (S.w 0) p (stepTowardZero (S.w 0 p)) ∈ validExtensions m k τ := by
    intro p q hpq _ hp_nz hq_m hconst_p
    let u := Function.update (S.w 0) p (stepTowardZero (S.w 0 p))
    have hwp_nz : S.w 0 p ≠ 0 := by omega
    have hu_sum : natAbsSum u + 1 = natAbsSum (S.w 0) := by
      have hst := stepTowardZero_natAbs hwp_nz
      have hcoord : ∀ c : Fin (k + 2), (u c).natAbs + (if c = p then 1 else 0) = (S.w 0 c).natAbs := by
        intro c
        by_cases hc : c = p
        · subst hc; simp [u, hst]
        · simp [u, hc]
      unfold natAbsSum
      have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun c _ => hcoord c
      simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
      exact hs
    have hu_not : u ∉ τ := by
      intro hu_mem
      rcases S.mem_iff.mp hu_mem with ⟨i, hi⟩
      have h1 : natAbsSum (S.w 0) ≤ natAbsSum (S.w i) := S.strictMono_sum.monotone (Fin.zero_le i)
      rw [hi] at h1
      omega
    have hu_cube : inGridCube m u := by
      intro c
      by_cases hc : c = p
      · subst hc; simp only [u, Function.update_self]
        have h1 := stepTowardZero_natAbs hwp_nz
        have h2 := (S.hemi _ (S.mem 0)).1.1 c
        omega
      · simp only [u, Function.update_of_ne hc]
        exact (S.hemi _ (S.mem 0)).1.1 c
    have hu_hemi : inUpperHemi m (k + 1) u := by
      refine ⟨⟨hu_cube, ⟨q, ?_⟩⟩, ?_⟩
      · simp only [u, Function.update_of_ne hpq.symm, hq_m]
      · by_cases hlast : Fin.last (k + 1) = p
        · simp only [u, hlast, Function.update_self]
          have hw_nn := (S.hemi _ (S.mem 0)).2
          rw [hlast] at hw_nn
          exact stepTowardZero_nonneg (lt_of_le_of_ne hw_nn (Ne.symm hwp_nz))
        · simp only [u, Function.update_of_ne hlast]
          exact (S.hemi _ (S.mem 0)).2
    rw [S.mem_validExtensions_iff]
    refine ⟨hu_cube, hu_not, hu_hemi, fun i => ?_⟩
    refine ⟨fun c => ?_, Or.inl fun c => ?_, fun c => ?_⟩
    · by_cases hc : c = p
      · subst hc; simp only [u, Function.update_self, hconst_p]
        exact stepTowardZero_mul_nonneg hwp_nz
      · simp only [u, Function.update_of_ne hc]
        exact S.kuhn.1 (S.w 0) (S.mem 0) (S.w i) (S.mem i) c
    · by_cases hc : c = p
      · subst hc; simp only [u, Function.update_self, hconst_p]
        have h1 := stepTowardZero_natAbs hwp_nz
        omega
      · simp only [u, Function.update_of_ne hc]
        exact S.coord_le (Fin.zero_le i) c
    · by_cases hc : c = p
      · subst hc; simp only [u, Function.update_self, hconst_p]
        have h1 := stepTowardZero_sub_natAbs hwp_nz
        omega
      · simp only [u, Function.update_of_ne hc]
        exact S.kuhn.2.2 (S.w 0) (S.mem 0) (S.w i) (S.mem i) c
  -- Split on |w 0 c₀| = m vs |w 0 c₀| < m
  have hc₀_le_m : (S.w 0 c₀).natAbs ≤ m := (S.hemi _ (S.mem 0)).1.1 c₀
  rcases eq_or_lt_of_le hc₀_le_m with hc₀_eq_m | hc₀_lt_m
  · -- Subcase 2a: |w 0 c₀| = m and |w 0 i₀| = m
    have hnot_eq : τ ∉ equatorSimplices m (k + 1) k := by
      intro heq
      simp only [equatorSimplices, kuhnSimplices, Finset.mem_filter] at heq
      have hlast0 : ∀ i, S.w i (Fin.last (k + 1)) = 0 := fun i => (heq.2.1 (S.w i) (S.mem i)).2
      have hlast_not_Δ : Fin.last (k + 1) ∉ Δ := by
        simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, hlast0, Int.natAbs_zero, lt_self_iff_false, not_false_eq_true]
      have hmem : Fin.last (k + 1) ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
        hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlast_not_Δ⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hm0 := hlast0 0
      rcases hmem with h | h <;> rw [h] at hm0
      · rw [hm0, Int.natAbs_zero] at hi₀; omega
      · rw [hm0, Int.natAbs_zero] at hc₀_eq_m; omega
    refine ⟨fun h => absurd h hnot_eq, fun _ => ?_⟩
    let u₁ := Function.update (S.w 0) i₀ (stepTowardZero (S.w 0 i₀))
    let u₂ := Function.update (S.w 0) c₀ (stepTowardZero (S.w 0 c₀))
    have hu₁_mem : u₁ ∈ validExtensions m k τ :=
      hlower_valid i₀ c₀ hc₀_ne_i₀.symm (Finset.mem_insert_self i₀ {c₀}) (by omega) hc₀_eq_m hconst_i₀
    have hu₂_mem : u₂ ∈ validExtensions m k τ :=
      hlower_valid c₀ i₀ hc₀_ne_i₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₀)) (by omega) hi₀ hconst_c₀
    have hu₁_ne_u₂ : u₁ ≠ u₂ := by
      intro h
      have hi := congrFun h i₀
      simp only [u₁, u₂, Function.update_self, Function.update_of_ne hc₀_ne_i₀.symm] at hi
      have hst := stepTowardZero_natAbs (a := S.w 0 i₀) (by omega)
      have := congrArg Int.natAbs hi
      omega
    have hvalid_eq : validExtensions m k τ = {u₁, u₂} := by
      apply Finset.Subset.antisymm
      · intro u hu
        rcases hno_between u hu with hlow | hhigh
        · rcases hu_below_Δ hu hlow with ⟨hle, hagree_Δ⟩
          have hu' := hu
          rw [S.mem_validExtensions_iff] at hu'
          rcases hu' with ⟨_, _, hu_hemi, hu_rel⟩
          -- u cannot drop both i₀ and c₀
          have hnot_both : (u i₀).natAbs = m ∨ (u c₀).natAbs = m := by
            rcases hu_hemi.1.2 with ⟨c, hc⟩
            by_cases hcΔ : c ∈ Δ
            · exfalso
              have hlt_c : (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs := (Finset.mem_filter.mp hcΔ).2
              have hle_last := (S.hemi _ (S.mem (Fin.last k))).1.1 c
              have := hle c
              omega
            · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
              rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
              rcases hc_mem with rfl | rfl
              · exact Or.inl hc
              · exact Or.inr hc
          -- u ≠ w 0 so at least one of i₀, c₀ drops
          have hnot_all_eq : (u i₀).natAbs < m ∨ (u c₀).natAbs < m := by
            by_contra h
            push_neg at h
            have heq0 : u = S.w 0 := by
              funext c
              by_cases hcΔ : c ∈ Δ
              · exact hagree_Δ c hcΔ
              · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                  hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
                rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
                rcases hc_mem with hc_eq | hc_eq
                · rw [hc_eq]; exact coord_eq_of_natAbs_eq ((hu_rel 0).1 i₀) ((hu_rel 0).2.2 i₀) (by have := hle i₀; omega)
                · rw [hc_eq]; exact coord_eq_of_natAbs_eq ((hu_rel 0).1 c₀) ((hu_rel 0).2.2 c₀) (by have := hle c₀; omega)
            rw [heq0] at hlow
            exact lt_irrefl _ hlow
          rcases hnot_both with hi₀_m | hc₀_m
          · -- i₀ stays m, c₀ drops
            have huc₀_lt : (u c₀).natAbs < m := by omega
            have hu_i₀ : u i₀ = S.w 0 i₀ :=
              coord_eq_of_natAbs_eq ((hu_rel 0).1 i₀) ((hu_rel 0).2.2 i₀) (by omega)
            have hu_c₀ : u c₀ = stepTowardZero (S.w 0 c₀) :=
              (eq_stepTowardZero_of (fun h => by rw [h, hc₀_eq_m] at huc₀_lt; omega)
                (hle c₀) ((hu_rel 0).1 c₀) ((hu_rel 0).2.2 c₀)).2
            have heq_u₂ : u = u₂ := by
              funext c
              by_cases hcΔ : c ∈ Δ
              · have hci₀ : c ≠ i₀ := fun h => hi₀_not_Δ (h ▸ hcΔ)
                have hcc₀ : c ≠ c₀ := fun h => hc₀_not_Δ (h ▸ hcΔ)
                simp only [u₂, Function.update_of_ne hcc₀]
                exact hagree_Δ c hcΔ
              · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                  hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
                rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
                rcases hc_mem with rfl | rfl
                · simp only [u₂, Function.update_of_ne hc₀_ne_i₀.symm]; exact hu_i₀
                · simp only [u₂, Function.update_self]; exact hu_c₀
            exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr heq_u₂)
          · -- c₀ stays m, i₀ drops
            have hui₀_lt : (u i₀).natAbs < m := by omega
            have hu_c₀ : u c₀ = S.w 0 c₀ :=
              coord_eq_of_natAbs_eq ((hu_rel 0).1 c₀) ((hu_rel 0).2.2 c₀) (by omega)
            have hu_i₀ : u i₀ = stepTowardZero (S.w 0 i₀) :=
              (eq_stepTowardZero_of (fun h => by rw [h, hi₀] at hui₀_lt; omega)
                (hle i₀) ((hu_rel 0).1 i₀) ((hu_rel 0).2.2 i₀)).2
            have heq_u₁ : u = u₁ := by
              funext c
              by_cases hcΔ : c ∈ Δ
              · have hci₀ : c ≠ i₀ := fun h => hi₀_not_Δ (h ▸ hcΔ)
                simp only [u₁, Function.update_of_ne hci₀]
                exact hagree_Δ c hcΔ
              · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                  hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
                rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
                rcases hc_mem with rfl | rfl
                · simp only [u₁, Function.update_self]; exact hu_i₀
                · simp only [u₁, Function.update_of_ne hc₀_ne_i₀]; exact hu_c₀
            rw [heq_u₁]
            exact Finset.mem_insert_self u₁ {u₂}
        · exfalso
          rcases hu_above_Δ hu hhigh with ⟨hle, hagree_Δ, hui₀⟩
          have hu' := hu
          rw [S.mem_validExtensions_iff] at hu'
          rcases hu' with ⟨hu_cube, _, _, hu_rel⟩
          have huc₀ : u c₀ = S.w (Fin.last k) c₀ := by
            have h1 := hle c₀
            have h2 := hu_cube c₀
            have h3 : (S.w (Fin.last k) c₀).natAbs = m := by rw [hconst_c₀, hc₀_eq_m]
            exact coord_eq_of_natAbs_eq ((hu_rel (Fin.last k)).1 c₀) ((hu_rel (Fin.last k)).2.2 c₀) (by omega)
          have heq_last : u = S.w (Fin.last k) := by
            funext c
            by_cases hcΔ : c ∈ Δ
            · exact hagree_Δ c hcΔ
            · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
              rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
              rcases hc_mem with rfl | rfl
              · exact hui₀
              · exact huc₀
          rw [heq_last] at hhigh
          exact lt_irrefl _ hhigh
      · intro u hu
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hu₁_mem
        · exact hu₂_mem
    rw [hvalid_eq, Finset.card_pair hu₁_ne_u₂]
  · -- Subcase 2b: |w 0 c₀| < m
    -- Helper: extending w (Fin.last k) at c₀ by val where (val - w 0 c₀).natAbs = 1, val.natAbs ≤ m, 0 ≤ val * w 0 c₀
    have habove_valid : ∀ (val : ℤ), (val.natAbs ≤ m) → (0 ≤ val * S.w 0 c₀) →
        (val - S.w 0 c₀).natAbs = 1 → (S.w 0 c₀).natAbs < val.natAbs →
        (c₀ = Fin.last (k + 1) → 0 ≤ val) →
        Function.update (S.w (Fin.last k)) c₀ val ∈ validExtensions m k τ := by
      intro val hval_m hval_mul hval_diff hval_gt hval_last
      let u := Function.update (S.w (Fin.last k)) c₀ val
      have hu_sum : natAbsSum (S.w (Fin.last k)) < natAbsSum u := by
        have hle_c : ∀ c, (S.w (Fin.last k) c).natAbs ≤ (u c).natAbs := by
          intro c
          by_cases hc : c = c₀
          · subst hc; simp only [u, Function.update_self, hconst_c₀]; exact le_of_lt hval_gt
          · simp only [u, Function.update_of_ne hc]; exact le_rfl
        refine Finset.sum_lt_sum (fun c _ => hle_c c) ⟨c₀, Finset.mem_univ c₀, ?_⟩
        simp only [u, Function.update_self, hconst_c₀]; exact hval_gt
      have hu_not : u ∉ τ := by
        intro hu_mem
        rcases S.mem_iff.mp hu_mem with ⟨i, hi⟩
        have h1 : natAbsSum (S.w i) ≤ natAbsSum (S.w (Fin.last k)) :=
          S.strictMono_sum.monotone (Fin.le_last i)
        rw [hi] at h1
        omega
      have hu_cube : inGridCube m u := by
        intro c
        by_cases hc : c = c₀
        · subst hc; simp only [u, Function.update_self]; exact hval_m
        · simp only [u, Function.update_of_ne hc]; exact (S.hemi _ (S.mem (Fin.last k))).1.1 c
      have hu_hemi : inUpperHemi m (k + 1) u := by
        refine ⟨⟨hu_cube, ⟨i₀, ?_⟩⟩, ?_⟩
        · simp only [u, Function.update_of_ne hc₀_ne_i₀.symm, hconst_i₀, hi₀]
        · by_cases hlast : c₀ = Fin.last (k + 1)
          · simp only [u, hlast, Function.update_self]; exact hval_last hlast
          · simp only [u, Function.update_of_ne (Ne.symm hlast)]; exact (S.hemi _ (S.mem (Fin.last k))).2
      rw [S.mem_validExtensions_iff]
      refine ⟨hu_cube, hu_not, hu_hemi, fun i => ?_⟩
      refine ⟨fun c => ?_, Or.inr fun c => ?_, fun c => ?_⟩
      · by_cases hc : c = c₀
        · subst hc; simp only [u, Function.update_self, hconst_c₀]; exact hval_mul
        · simp only [u, Function.update_of_ne hc]
          exact S.kuhn.1 (S.w (Fin.last k)) (S.mem (Fin.last k)) (S.w i) (S.mem i) c
      · by_cases hc : c = c₀
        · subst hc; simp only [u, Function.update_self, hconst_c₀]; exact le_of_lt hval_gt
        · simp only [u, Function.update_of_ne hc]; exact S.coord_le (Fin.le_last i) c
      · by_cases hc : c = c₀
        · subst hc; simp only [u, Function.update_self, hconst_c₀]; omega
        · simp only [u, Function.update_of_ne hc]
          exact S.kuhn.2.2 (S.w (Fin.last k)) (S.mem (Fin.last k)) (S.w i) (S.mem i) c
    by_cases hα : S.w 0 c₀ = 0
    · -- α = 0: equator iff c₀ = Fin.last (k + 1)
      have hequator_iff : τ ∈ equatorSimplices m (k + 1) k ↔ c₀ = Fin.last (k + 1) := by
        constructor
        · intro heq
          simp only [equatorSimplices, kuhnSimplices, Finset.mem_filter] at heq
          have hlast0 : ∀ i, S.w i (Fin.last (k + 1)) = 0 := fun i => (heq.2.1 (S.w i) (S.mem i)).2
          have hlast_not_Δ : Fin.last (k + 1) ∉ Δ := by
            simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, hlast0, Int.natAbs_zero, lt_self_iff_false, not_false_eq_true]
          have hmem : Fin.last (k + 1) ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
            hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlast_not_Δ⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exfalso; have hm0 := hlast0 0; rw [h] at hm0; rw [hm0, Int.natAbs_zero] at hi₀; omega
          · exact h.symm
        · intro hc₀_last
          simp only [equatorSimplices, kuhnSimplices, Finset.mem_filter]
          have hτ' := S.hemi
          refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, fun v hv => ?_, S.kuhn⟩
          · exact fun v hv => mem_gridCubeFinset_iff.mpr (hτ' v hv).1.1
          · have hinj : Function.Injective S.w := fun i j hij =>
              S.strictMono_sum.injective (congrArg natAbsSum hij)
            rw [← S.image_eq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
          · rcases S.mem_iff.mp hv with ⟨i, rfl⟩
            refine ⟨(hτ' (S.w i) (S.mem i)).1, ?_⟩
            rw [← hc₀_last, hconst_c₀, hα]
      -- In α = 0, NO u can be below w 0!
      have hno_below : ∀ u ∈ validExtensions m k τ, ¬ (natAbsSum u < natAbsSum (S.w 0)) := by
        intro u hu hlow
        rcases hu_below_Δ hu hlow with ⟨hle, hagree_Δ⟩
        have hu' := hu
        rw [S.mem_validExtensions_iff] at hu'
        rcases hu' with ⟨_, _, hu_hemi, hu_rel⟩
        have huc₀ : u c₀ = 0 := by
          have := hle c₀; rw [hα, Int.natAbs_zero] at this; omega
        have hui₀ : u i₀ = S.w 0 i₀ := by
          have h1 : (u i₀).natAbs = m := by
            rcases hu_hemi.1.2 with ⟨c, hc⟩
            by_cases hcΔ : c ∈ Δ
            · exfalso
              have hlt_c : (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs := (Finset.mem_filter.mp hcΔ).2
              have hle_last := (S.hemi _ (S.mem (Fin.last k))).1.1 c
              have := hle c; omega
            · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
              rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
              rcases hc_mem with hc_eq | hc_eq
              · rw [hc_eq] at hc; exact hc
              · exfalso; rw [hc_eq, huc₀, Int.natAbs_zero] at hc; omega
          exact coord_eq_of_natAbs_eq ((hu_rel 0).1 i₀) ((hu_rel 0).2.2 i₀) (by omega)
        have heq0 : u = S.w 0 := by
          funext c
          by_cases hcΔ : c ∈ Δ
          · exact hagree_Δ c hcΔ
          · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
              hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
            rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
            rcases hc_mem with rfl | rfl
            · exact hui₀
            · rw [huc₀, hα]
        rw [heq0] at hlow
        exact lt_irrefl _ hlow
      let u_pos := Function.update (S.w (Fin.last k)) c₀ (1 : ℤ)
      let u_neg := Function.update (S.w (Fin.last k)) c₀ (-1 : ℤ)
      have hup_mem : u_pos ∈ validExtensions m k τ :=
        habove_valid 1 (by omega) (by rw [hα]; simp) (by rw [hα]; simp)
          (by rw [hα]; simp) (fun _ => by omega)
      have hun_ne_up : u_neg ≠ u_pos := by
        intro h
        have hc := congrFun h c₀
        simp only [u_neg, u_pos, Function.update_self] at hc
        omega
      have hchar : ∀ u ∈ validExtensions m k τ, u = u_pos ∨ u = u_neg := by
        intro u hu
        have hhigh : natAbsSum (S.w (Fin.last k)) < natAbsSum u := by
          rcases hno_between u hu with hlow | hhigh
          · exact absurd hlow (hno_below u hu)
          · exact hhigh
        rcases hu_above_Δ hu hhigh with ⟨hle, hagree_Δ, hui₀⟩
        have hu' := hu
        rw [S.mem_validExtensions_iff] at hu'
        rcases hu' with ⟨_, _, _, hu_rel⟩
        have huc₀_ne : u c₀ ≠ 0 := by
          intro h0
          have heq_last : u = S.w (Fin.last k) := by
            funext c
            by_cases hcΔ : c ∈ Δ
            · exact hagree_Δ c hcΔ
            · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
              rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
              rcases hc_mem with rfl | rfl
              · exact hui₀
              · rw [hconst_c₀, hα, h0]
          rw [heq_last] at hhigh
          exact lt_irrefl _ hhigh
        have huc₀_diff : (u c₀ - S.w 0 c₀).natAbs ≤ 1 := (hu_rel 0).2.2 c₀
        rw [hα, sub_zero] at huc₀_diff
        have hpm : u c₀ = 1 ∨ u c₀ = -1 := by omega
        rcases hpm with h1 | h1
        · left; funext c
          by_cases hcc : c = c₀
          · subst hcc; simp only [u_pos, Function.update_self, h1]
          · simp only [u_pos, Function.update_of_ne hcc]
            by_cases hcΔ : c ∈ Δ
            · exact hagree_Δ c hcΔ
            · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
              rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
              rcases hc_mem with rfl | rfl
              · exact hui₀
              · exact absurd rfl hcc
        · right; funext c
          by_cases hcc : c = c₀
          · subst hcc; simp only [u_neg, Function.update_self, h1]
          · simp only [u_neg, Function.update_of_ne hcc]
            by_cases hcΔ : c ∈ Δ
            · exact hagree_Δ c hcΔ
            · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
              rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
              rcases hc_mem with rfl | rfl
              · exact hui₀
              · exact absurd rfl hcc
      constructor
      · intro heq
        have hc₀_last := hequator_iff.mp heq
        have hvalid_eq : validExtensions m k τ = {u_pos} := by
          apply Finset.Subset.antisymm
          · intro u hu
            rcases hchar u hu with rfl | rfl
            · exact Finset.mem_singleton_self u_pos
            · exfalso
              have hu' := hu
              rw [S.mem_validExtensions_iff] at hu'
              have hnn := hu'.2.2.1.2
              simp only [u_neg, ← hc₀_last, Function.update_self] at hnn
              omega
          · intro u hu
            rw [Finset.mem_singleton] at hu
            exact hu ▸ hup_mem
        rw [hvalid_eq, Finset.card_singleton]
      · intro hneq
        have hc₀_ne_last : c₀ ≠ Fin.last (k + 1) := fun h => hneq (hequator_iff.mpr h)
        have hun_mem : u_neg ∈ validExtensions m k τ :=
          habove_valid (-1) (by omega) (by rw [hα]; simp) (by rw [hα]; simp)
            (by rw [hα]; simp) (fun h => absurd h hc₀_ne_last)
        have hvalid_eq : validExtensions m k τ = {u_pos, u_neg} := by
          apply Finset.Subset.antisymm
          · intro u hu
            rcases hchar u hu with rfl | rfl
            · exact Finset.mem_insert_self u_pos {u_neg}
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u_neg)
          · intro u hu
            rw [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact hup_mem
            · exact hun_mem
        rw [hvalid_eq, Finset.card_pair hun_ne_up.symm]
    · -- α ≠ 0 and |α| < m
      have hnot_eq : τ ∉ equatorSimplices m (k + 1) k := by
        intro heq
        simp only [equatorSimplices, kuhnSimplices, Finset.mem_filter] at heq
        have hlast0 : ∀ i, S.w i (Fin.last (k + 1)) = 0 := fun i => (heq.2.1 (S.w i) (S.mem i)).2
        have hlast_not_Δ : Fin.last (k + 1) ∉ Δ := by
          simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, hlast0, Int.natAbs_zero, lt_self_iff_false, not_false_eq_true]
        have hmem : Fin.last (k + 1) ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
          hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlast_not_Δ⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        have hm0 := hlast0 0
        rcases hmem with h | h <;> rw [h] at hm0
        · rw [hm0, Int.natAbs_zero] at hi₀; omega
        · exact hα hm0
      refine ⟨fun h => absurd h hnot_eq, fun _ => ?_⟩
      let u_lo := Function.update (S.w 0) c₀ (stepTowardZero (S.w 0 c₀))
      let u_hi := Function.update (S.w (Fin.last k)) c₀ (stepAwayFromZero (S.w 0 c₀))
      have hulo_mem : u_lo ∈ validExtensions m k τ :=
        hlower_valid c₀ i₀ hc₀_ne_i₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₀))
          (Int.natAbs_ne_zero.mpr hα) hi₀ hconst_c₀
      have huhi_mem : u_hi ∈ validExtensions m k τ :=
        habove_valid (stepAwayFromZero (S.w 0 c₀))
          (by rw [stepAwayFromZero_natAbs]; omega)
          stepAwayFromZero_mul_nonneg
          stepAwayFromZero_sub_natAbs
          (by rw [stepAwayFromZero_natAbs]; omega)
          (fun hlast => by
            have hnn := (S.hemi _ (S.mem 0)).2
            rw [← hlast] at hnn
            exact stepAwayFromZero_nonneg hnn)
      have hulo_ne_uhi : u_lo ≠ u_hi := by
        intro h
        have hc := congrFun h c₀
        simp only [u_lo, u_hi, Function.update_self] at hc
        have h1 := stepTowardZero_natAbs hα
        have h2 := stepAwayFromZero_natAbs (a := S.w 0 c₀)
        have := congrArg Int.natAbs hc
        omega
      have hvalid_eq : validExtensions m k τ = {u_lo, u_hi} := by
        apply Finset.Subset.antisymm
        · intro u hu
          rcases hno_between u hu with hlow | hhigh
          · rcases hu_below_Δ hu hlow with ⟨hle, hagree_Δ⟩
            have hu' := hu
            rw [S.mem_validExtensions_iff] at hu'
            rcases hu' with ⟨_, _, hu_hemi, hu_rel⟩
            have hui₀ : u i₀ = S.w 0 i₀ := by
              have h1 : (u i₀).natAbs = m := by
                rcases hu_hemi.1.2 with ⟨c, hc⟩
                by_cases hcΔ : c ∈ Δ
                · exfalso
                  have hlt_c : (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs := (Finset.mem_filter.mp hcΔ).2
                  have hle_last := (S.hemi _ (S.mem (Fin.last k))).1.1 c
                  have := hle c; omega
                · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                    hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
                  rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
                  rcases hc_mem with hc_eq | hc_eq
                  · rw [hc_eq] at hc; exact hc
                  · exfalso; rw [hc_eq] at hc; have := hle c₀; omega
              exact coord_eq_of_natAbs_eq ((hu_rel 0).1 i₀) ((hu_rel 0).2.2 i₀) (by omega)
            have huc₀_ne : u c₀ ≠ S.w 0 c₀ := by
              intro h0
              have heq0 : u = S.w 0 := by
                funext c
                by_cases hcΔ : c ∈ Δ
                · exact hagree_Δ c hcΔ
                · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                    hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
                  rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
                  rcases hc_mem with rfl | rfl
                  · exact hui₀
                  · exact h0
              rw [heq0] at hlow
              exact lt_irrefl _ hlow
            have huc₀ : u c₀ = stepTowardZero (S.w 0 c₀) :=
              (eq_stepTowardZero_of huc₀_ne (hle c₀) ((hu_rel 0).1 c₀) ((hu_rel 0).2.2 c₀)).2
            have heq_ulo : u = u_lo := by
              funext c
              by_cases hcΔ : c ∈ Δ
              · have hcc₀ : c ≠ c₀ := fun h => hc₀_not_Δ (h ▸ hcΔ)
                simp only [u_lo, Function.update_of_ne hcc₀]
                exact hagree_Δ c hcΔ
              · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                  hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
                rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
                rcases hc_mem with rfl | rfl
                · simp only [u_lo, Function.update_of_ne hc₀_ne_i₀.symm]; exact hui₀
                · simp only [u_lo, Function.update_self]; exact huc₀
            rw [heq_ulo]
            exact Finset.mem_insert_self u_lo {u_hi}
          · rcases hu_above_Δ hu hhigh with ⟨hle, hagree_Δ, hui₀⟩
            have hu' := hu
            rw [S.mem_validExtensions_iff] at hu'
            rcases hu' with ⟨_, _, _, hu_rel⟩
            have huc₀_ne : u c₀ ≠ S.w 0 c₀ := by
              intro h0
              have heq_last : u = S.w (Fin.last k) := by
                funext c
                by_cases hcΔ : c ∈ Δ
                · exact hagree_Δ c hcΔ
                · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                    hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
                  rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
                  rcases hc_mem with rfl | rfl
                  · exact hui₀
                  · rw [hconst_c₀, h0]
              rw [heq_last] at hhigh
              exact lt_irrefl _ hhigh
            have huc₀ : u c₀ = stepAwayFromZero (S.w 0 c₀) := by
              have hle_c := hle c₀
              rw [hconst_c₀] at hle_c
              exact eq_stepAwayFromZero_of hα hle_c huc₀_ne ((hu_rel 0).1 c₀) ((hu_rel 0).2.2 c₀)
            have heq_uhi : u = u_hi := by
              funext c
              by_cases hcΔ : c ∈ Δ
              · have hcc₀ : c ≠ c₀ := fun h => hc₀_not_Δ (h ▸ hcΔ)
                simp only [u_hi, Function.update_of_ne hcc₀]
                exact hagree_Δ c hcΔ
              · have hc_mem : c ∈ ({i₀, c₀} : Finset (Fin (k + 2))) :=
                  hcomp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcΔ⟩
                rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
                rcases hc_mem with rfl | rfl
                · simp only [u_hi, Function.update_of_ne hc₀_ne_i₀.symm]; exact hui₀
                · simp only [u_hi, Function.update_self]; exact huc₀
            exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr heq_uhi)
        · intro u hu
          rw [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hulo_mem
          · exact huhi_mem
      rw [hvalid_eq, Finset.card_pair hulo_ne_uhi]

end CaseDeltaMissing

section MainTheorems

private lemma delta_card_cases {m k : ℕ} {τ : Finset (Fin (k + 2) → ℤ)}
    (S : SortedSimplex m k τ) :
    ∃ i₀ : Fin (k + 2), (S.w 0 i₀).natAbs = m ∧
      let Δ := Finset.univ.filter (fun c : Fin (k + 2) => (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs)
      (Δ.card = k + 1 ∨ Δ.card = k) := by
  classical
  rcases (S.hemi (S.w 0) (S.mem 0)).1.2 with ⟨i₀, hi₀⟩
  refine ⟨i₀, hi₀, ?_⟩
  let Δ := Finset.univ.filter (fun c : Fin (k + 2) => (S.w 0 c).natAbs < (S.w (Fin.last k) c).natAbs)
  have hsum_last := natAbsSum_diff_eq_filter_card
    (S.kuhn.1 (S.w 0) (S.mem 0) (S.w (Fin.last k)) (S.mem (Fin.last k)))
    (S.kuhn.2.2 (S.w 0) (S.mem 0) (S.w (Fin.last k)) (S.mem (Fin.last k)))
    (fun c => S.coord_le (Fin.zero_le (Fin.last k)) c)
  have hge_k := strictMono_add_le S.strictMono_sum (Fin.last k)
  simp only [Fin.val_last] at hge_k
  have hi₀_not_Δ : i₀ ∉ Δ := by
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have hle := (S.hemi _ (S.mem (Fin.last k))).1.1 i₀
    omega
  have hΔ_sub : Δ ⊆ Finset.univ.erase i₀ := fun c hc =>
    Finset.mem_erase.mpr ⟨fun h => hi₀_not_Δ (h ▸ hc), Finset.mem_univ c⟩
  have hΔ_le : Δ.card ≤ k + 1 := by
    calc Δ.card ≤ (Finset.univ.erase i₀).card := Finset.card_le_card hΔ_sub
      _ = k + 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
  dsimp only
  dsimp only [Δ] at hsum_last hΔ_le
  omega

/-- Every `k`-simplex on the equator `E^{k+1} ⊂ H_+^{k+1}` is contained in
exactly `1` upper-hemisphere `(k + 1)`-simplex. -/
theorem upperCofacets_card_of_equator {m k : ℕ} (hm : 1 ≤ m)
    {τ : Finset (Fin (k + 2) → ℤ)}
    (hτ : τ ∈ equatorSimplices m (k + 1) k) :
    (upperCofacets m k τ).card = 1 := by
  have hτ_upper : τ ∈ upperHemiSimplices m (k + 1) k := equatorSimplices_subset_upperHemi hτ
  rw [upperCofacets_card_eq_validExtensions_card hτ_upper]
  let S := mkSortedSimplex hτ_upper
  rcases delta_card_cases S with ⟨i₀, hi₀, hfull | hmiss⟩
  · exfalso
    exact (card_validExtensions_of_delta_eq_succ hm S i₀ hi₀ hfull).1 hτ
  · exact (card_validExtensions_of_delta_eq hm S i₀ hi₀ hmiss).1 hτ

/-- Every `k`-simplex in the upper hemisphere `H_+^{k+1}` not lying in the equator
is contained in exactly `2` upper-hemisphere `(k + 1)`-simplices. -/
theorem upperCofacets_card_of_not_equator {m k : ℕ} (hm : 1 ≤ m)
    {τ : Finset (Fin (k + 2) → ℤ)}
    (hτ : τ ∈ upperHemiSimplices m (k + 1) k)
    (hneq : τ ∉ equatorSimplices m (k + 1) k) :
    (upperCofacets m k τ).card = 2 := by
  rw [upperCofacets_card_eq_validExtensions_card hτ]
  let S := mkSortedSimplex hτ
  rcases delta_card_cases S with ⟨i₀, hi₀, hfull | hmiss⟩
  · exact (card_validExtensions_of_delta_eq_succ hm S i₀ hi₀ hfull).2
  · exact (card_validExtensions_of_delta_eq hm S i₀ hi₀ hmiss).2 hneq

end MainTheorems

end Impl.CubeTriangulation.Pseudomanifold
