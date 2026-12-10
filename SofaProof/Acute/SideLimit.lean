import SofaProof.Acute.PolyCells
import SofaProof.Acute.MeasureUpgrade

/-!
# Proposition 7.3.2: the measure bounds ("Limit of the side bounds")

This file proves `Prop732Sigma`, the measure bounds of Proposition 7.3.2,

  `dσ^α_K ≤ k_θ(g⁺) dt` on `[0, ω)`,  `dσ^β_K ≤ k_θ(f⁻) dt` on `(0, ω]`,

for every ω-cap `K` that is a Hausdorff limit of polygon caps on refining dyadic meshes with
vanishing total defect. The input is the discrete inequality, Proposition 7.2.3, for the polygon
caps (`Prop723`) and for their reflections (`Prop723Refl`, the form in which the proof of
Proposition 7.3.2 uses Proposition 7.2.3 on the `β`-side). The rest is Lemma 7.3.1 (from sides
to curvature), which is proved here:

1. *Spreading each mass over a mesh cell* (`edgeLength_al_le_integral`,
   `edgeLength_be_le_integral`). The contact `v⁺_K(β(·))` is constant on `[t, t + δ)`, so
   `g⁺` is Lipschitz there and `k_θ(g⁺(t)) δ ≤ ∫_t^{t+δ} k_θ(g⁺) + O(δ²)`. On the `β`-side the
   cell is `(t − δ, t]`.
2. *Summing the cells* (`sigmaK_Ioc_le_al`, `sigmaK_Ioc_le_be`). Each mesh cell carries the mass
   of its right endpoint, and the empty arcs `(−π/2, α(0)]` and `(β(ω), α(ω) + π)` carry none.
   Hence `σ_K((x, y]) ≤ ∫ k_θ(g⁺) + E_Θ(K) + O(δ)`.
3. *The limit* (`sigmaK_Ioc_le_al_limit`, `sigmaK_Ioc_le_be_limit`): at continuity points
   `x, y` of the limit measure, by weak convergence and Lemma 7.1.3 (`ArmConv`).
4. *From intervals to measures* (`MeasureUpgrade.restrict_le_of_Ioc_le`).

## Main statements

* `Prop723`, `Prop723Refl`: Proposition 7.2.3 (named hypotheses).
* `prop732Sigma_of`: `Prop723 → Prop723Refl → Prop732Sigma`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

/-- **Proposition 7.2.3** (discrete inequality). Let `K` be a polygon ω-cap with angle set
`Θ_n`, step `δ = ω/n` and `K ⊆ B(0, R)`. For each `t ∈ Θ_n`,
`σ_K({α(t)}) ≤ k_θ(g⁺(t)) δ + d_K(α(t))⁺ + O_{θ,ω,R}(δ²)`. (The paper states this with a
diameter bound `D`; `K ⊆ B(0, R)` gives `D = 2R`. The case `t = 0` of the paper is trivial,
since `α(0)` is not a normal of `K`; see `PolyCells.sigmaK_Ioc_al_zero`.) -/
def Prop723 : Prop :=
  ∀ θ ω, Setup θ ω → ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ (n : ℕ) (K : Set ℝ²), N ≤ n → 1 < n →
    IsPolyCapθ θ ω (uniformAngles ω n) K → (∀ p ∈ K, ‖p‖ ≤ R) →
    ∀ t ∈ uniformAngles ω n,
      edgeLength K (al θ t) ≤ kθ θ (armGp θ K t) * (ω / n) +
        max (defectθ θ ω (uniformAngles ω n) K (al θ t)) 0 + C * (ω / n) ^ 2

/-- **Proposition 7.2.3 for the reflection** (proof of Proposition 7.3.2, "Consequences":
reflection preserves the defects and exchanges `f^±_{RK}(t)` with `g^∓_K(ω − t)`). For each
`t ∈ Θ_n`, `σ_K({β(t)}) ≤ k_θ(f⁻(t)) δ + d_K(β(t))⁺ + O_{θ,ω,R}(δ²)`. -/
def Prop723Refl : Prop :=
  ∀ θ ω, Setup θ ω → ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ (n : ℕ) (K : Set ℝ²), N ≤ n → 1 < n →
    IsPolyCapθ θ ω (uniformAngles ω n) K → (∀ p ∈ K, ‖p‖ ≤ R) →
    ∀ t ∈ uniformAngles ω n,
      edgeLength K (be t) ≤ kθ θ (armFm θ K t) * (ω / n) +
        max (defectθ θ ω (uniformAngles ω n) K (be t)) 0 + C * (ω / n) ^ 2

namespace SideLimit

variable {θ ω : ℝ} {K : Set ℝ²} {n : ℕ}

theorem node_mem_uniformAngles {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    (j : ℝ) * (ω / n) ∈ uniformAngles ω n := by
  rw [← mul_div_assoc]
  exact Finset.mem_image.2 ⟨j, Finset.mem_Ioo.2 ⟨hj0, hjn⟩, rfl⟩

/-! ## Step 1: spreading a mass over its cell -/

/-- The mass at `α(jδ)` is at most `∫_{jδ}^{(j+1)δ} k_θ(g⁺) + d⁺ + C' δ²`. -/
theorem edgeLength_al_le_integral (hs : Setup θ ω) (hn : 1 < n)
    (hK : IsPolyCapθ θ ω (uniformAngles ω n) K) {R : ℝ} (hR : ∀ p ∈ K, ‖p‖ ≤ R) {C : ℝ}
    (hC : ∀ t ∈ uniformAngles ω n, edgeLength K (al θ t) ≤ kθ θ (armGp θ K t) * (ω / n) +
        max (defectθ θ ω (uniformAngles ω n) K (al θ t)) 0 + C * (ω / n) ^ 2)
    {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    edgeLength K (al θ (j * (ω / n))) ≤
      (∫ t in Ioc ((j : ℝ) * (ω / n)) (j * (ω / n) + ω / n), kθ θ (armGp θ K t)) +
        max (defectθ θ ω (uniformAngles ω n) K (al θ (j * (ω / n)))) 0 +
        (C + lipC θ R / sin θ) * (ω / n) ^ 2 := by
  have h1 := hC _ (node_mem_uniformAngles hj0 hjn)
  have h2 := kθ_armGp_le_integral hs.sin_pos hK.1.isCompact hK.1.nonempty hR
    (step_pos hs.ω_pos (by omega)) (vtxP_be_const hs hn hK hj0 hjn)
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo] at h2
  nlinarith

/-- The mass at `β(jδ)` is at most `∫_{(j−1)δ}^{jδ} k_θ(f⁻) + d⁺ + C' δ²`. -/
theorem edgeLength_be_le_integral (hs : Setup θ ω) (hn : 1 < n)
    (hK : IsPolyCapθ θ ω (uniformAngles ω n) K) {R : ℝ} (hR : ∀ p ∈ K, ‖p‖ ≤ R) {C : ℝ}
    (hC : ∀ t ∈ uniformAngles ω n, edgeLength K (be t) ≤ kθ θ (armFm θ K t) * (ω / n) +
        max (defectθ θ ω (uniformAngles ω n) K (be t)) 0 + C * (ω / n) ^ 2)
    {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    edgeLength K (be (j * (ω / n))) ≤
      (∫ t in Ioc ((j : ℝ) * (ω / n) - ω / n) (j * (ω / n)), kθ θ (armFm θ K t)) +
        max (defectθ θ ω (uniformAngles ω n) K (be (j * (ω / n)))) 0 +
        (C + lipC θ R / sin θ) * (ω / n) ^ 2 := by
  have h1 := hC _ (node_mem_uniformAngles hj0 hjn)
  have h2 := kθ_armFm_le_integral hs.sin_pos hK.1.isCompact hK.1.nonempty hR
    (step_pos hs.ω_pos (by omega)) (vtxM_al_const hs hn hK hj0 hjn)
  nlinarith

/-! ## Step 2: summing the cells -/

/-- The defects of the `α`-nodes add up to at most `E_Θ(K)`. -/
theorem sum_defect_al_le (hω : 0 < ω) (hn : 0 < n) (J : Finset ℕ) (hJ : J ⊆ Finset.Ioo 0 n) :
    ∑ j ∈ J, max (defectθ θ ω (uniformAngles ω n) K (al θ (j * (ω / n)))) 0 ≤
      totalDefectθ θ ω (uniformAngles ω n) K := by
  have hδ := step_pos hω hn
  have hinj : Set.InjOn (fun j : ℕ => al θ (j * (ω / n))) J := by
    intro i _ j _ h
    simp only [al, add_left_inj] at h
    exact_mod_cast mul_right_cancel₀ hδ.ne' h
  rw [totalDefectθ, ← Finset.sum_image (f := fun φ => max (defectθ θ ω (uniformAngles ω n) K φ) 0)
    hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => le_max_right _ _
  intro φ hφ
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hφ
  have hj' := Finset.mem_Ioo.1 (hJ hj)
  simp only [diamondθFin, Finset.mem_union]
  exact Or.inl (Or.inl (Finset.mem_image.2 ⟨_, node_mem_uniformAngles hj'.1 hj'.2, rfl⟩))

/-- The defects of the `β`-nodes add up to at most `E_Θ(K)`. -/
theorem sum_defect_be_le (hω : 0 < ω) (hn : 0 < n) (J : Finset ℕ) (hJ : J ⊆ Finset.Ioo 0 n) :
    ∑ j ∈ J, max (defectθ θ ω (uniformAngles ω n) K (be (j * (ω / n)))) 0 ≤
      totalDefectθ θ ω (uniformAngles ω n) K := by
  have hδ := step_pos hω hn
  have hinj : Set.InjOn (fun j : ℕ => be (j * (ω / n))) J := by
    intro i _ j _ h
    simp only [be, add_left_inj] at h
    exact_mod_cast mul_right_cancel₀ hδ.ne' h
  rw [totalDefectθ, ← Finset.sum_image (f := fun φ => max (defectθ θ ω (uniformAngles ω n) K φ) 0)
    hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => le_max_right _ _
  intro φ hφ
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hφ
  have hj' := Finset.mem_Ioo.1 (hJ hj)
  simp only [diamondθFin, Finset.mem_union]
  exact Or.inl (Or.inr (Finset.mem_image.2 ⟨_, node_mem_uniformAngles hj'.1 hj'.2, rfl⟩))

theorem card_mul_le {J : Finset ℕ} (hJ : J ⊆ Finset.Ioo 0 n) {c : ℝ} (hc : 0 ≤ c) :
    (J.card : ℝ) * c ≤ n * c := by
  have h1 : J.card ≤ (Finset.Ioo 0 n).card := Finset.card_le_card hJ
  have h2 : (Finset.Ioo 0 n).card ≤ n := by simp
  have : (J.card : ℝ) ≤ n := by exact_mod_cast h1.trans h2
  exact mul_le_mul_of_nonneg_right this hc

theorem natCast_mul_step (hn : 0 < n) : (n : ℝ) * (ω / n) = ω := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- **The polygon bound on the `α`-side** (proof of Lemma 7.3.1). For a polygon cap and
`−π/2 < x < y` with `α(0) < y ≤ α((n−1)δ)`,
`σ_K((x, y]) ≤ ∫_{max(x−α(0), 0)}^{y−α(0)} k_θ(g⁺) + E_Θ(K) + C δ`. -/
theorem sigmaK_Ioc_le_al (h723 : Prop723) (hs : Setup θ ω) (R : ℝ) :
    ∃ (C : ℝ) (N : ℕ), ∀ (n : ℕ) (K : Set ℝ²), N ≤ n → 1 < n →
      IsPolyCapθ θ ω (uniformAngles ω n) K → (∀ p ∈ K, ‖p‖ ≤ R) →
      ∀ x y : ℝ, -(π / 2) < x → x < y → al θ 0 < y → y ≤ al θ (((n : ℝ) - 1) * (ω / n)) →
        (sigmaK K (Ioc x y)).toReal ≤
          (∫ t in Ioc (max (x - al θ 0) 0) (y - al θ 0), kθ θ (armGp θ K t)) +
            totalDefectθ θ ω (uniformAngles ω n) K + C * (ω / n) := by
  obtain ⟨C₀, N, hC⟩ := h723 θ ω hs R
  refine ⟨(max C₀ 0 + lipC θ R / sin θ) * ω + 2 * kBound θ R, N, ?_⟩
  intro n K hN hn hK hR x y hx hxy hy0 hy1
  have hsn := hs.sin_pos
  have hn0 : 0 < n := by omega
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have hR0 : 0 ≤ R := by obtain ⟨p, hp⟩ := hne; exact (norm_nonneg p).trans (hR p hp)
  set δ := ω / n with hδdef
  have hδ : 0 < δ := step_pos hs.ω_pos hn0
  set c := π / 2 - θ with hcdef
  have hal : ∀ z, al θ z = c + z := fun z => by simp only [al, hcdef]; ring
  rw [hal] at hy0 hy1 ⊢
  simp only [add_zero] at hy0 ⊢
  set J := cellIdx c δ x y n with hJdef
  have hJsub : J ⊆ Finset.Ioo 0 n := Finset.filter_subset _ _
  -- the measure is carried by the cells
  have hfirst : sigmaK K (Ioc x c) = 0 := by
    have := sigmaK_Ioc_al_zero hs hK hx; rwa [hal, add_zero] at this
  have hlast : Ioc (c + ((n : ℝ) - 1) * δ) y = ∅ := Ioc_eq_empty (not_lt.2 hy1)
  have hcells : ∀ j ∈ J, sigmaK K (Ioc (c + ((j : ℝ) - 1) * δ) (c + j * δ)) =
      ENNReal.ofReal (edgeLength K (al θ (j * δ))) := by
    intro j hj
    obtain ⟨⟨hj0, hjn⟩, -, -⟩ := mem_cellIdx.1 hj
    have := sigmaK_cell_al hs hn hK hj0 hjn.le
    rw [sigmaK_singleton hKc hne, hal, hal] at this
    rw [hal]; exact this
  have hmeas : sigmaK K (Ioc x y) ≤
      ENNReal.ofReal (∑ j ∈ J, edgeLength K (al θ (j * δ))) := by
    calc sigmaK K (Ioc x y) ≤ sigmaK K (Ioc x c ∪
          (⋃ j ∈ J, Ioc (c + ((j : ℝ) - 1) * δ) (c + j * δ)) ∪
          Ioc (c + ((n : ℝ) - 1) * δ) y) := measure_mono (Ioc_subset_cells hδ n)
      _ ≤ sigmaK K (Ioc x c) + sigmaK K (⋃ j ∈ J, Ioc (c + ((j : ℝ) - 1) * δ) (c + j * δ)) +
          sigmaK K (Ioc (c + ((n : ℝ) - 1) * δ) y) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ 0 + ∑ j ∈ J, sigmaK K (Ioc (c + ((j : ℝ) - 1) * δ) (c + j * δ)) + 0 := by
        rw [hfirst, hlast, measure_empty]
        gcongr
        exact measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (∑ j ∈ J, edgeLength K (al θ (j * δ))) := by
        rw [zero_add, add_zero, ENNReal.ofReal_sum_of_nonneg
          (fun j _ => edgeLength_nonneg hKc hne _)]
        exact Finset.sum_congr rfl hcells
  have hreal : (sigmaK K (Ioc x y)).toReal ≤ ∑ j ∈ J, edgeLength K (al θ (j * δ)) :=
    ENNReal.toReal_le_of_le_ofReal
      (Finset.sum_nonneg fun j _ => edgeLength_nonneg hKc hne _) hmeas
  -- the cell bounds
  have hC' : ∀ t ∈ uniformAngles ω n, edgeLength K (al θ t) ≤ kθ θ (armGp θ K t) * (ω / n) +
      max (defectθ θ ω (uniformAngles ω n) K (al θ t)) 0 + max C₀ 0 * (ω / n) ^ 2 := by
    intro t ht
    have := hC n K hN hn hK hR t ht
    nlinarith [le_max_left C₀ 0, sq_nonneg (ω / n)]
  set C₁ := max C₀ 0 + lipC θ R / sin θ with hC₁
  have hC₁0 : 0 ≤ C₁ := by
    have : 0 ≤ lipC θ R := by unfold lipC; positivity
    have : 0 ≤ lipC θ R / sin θ := div_nonneg this hsn.le
    linarith [le_max_right C₀ 0]
  have hcell : ∀ j ∈ J, edgeLength K (al θ (j * δ)) ≤
      (∫ t in Ioc ((j : ℝ) * δ) (j * δ + δ), kθ θ (armGp θ K t)) +
        max (defectθ θ ω (uniformAngles ω n) K (al θ (j * δ))) 0 + C₁ * δ ^ 2 := by
    intro j hj
    obtain ⟨⟨hj0, hjn⟩, -, -⟩ := mem_cellIdx.1 hj
    have := edgeLength_al_le_integral hs hn hK hR hC' hj0 hjn
    rw [hal] at this ⊢
    exact this
  -- sum of the cell integrals
  set L := max (x - c) 0 with hL
  set U := y - c with hU
  have hint := sum_setIntegral_cells_le (F := fun t => kθ θ (armGp θ K t))
    (fun t => kθ_nonneg _ _) (δ := δ) (L := L - 0) (U := U + 2 * δ) (lo := fun j => j * δ)
    (fun i j hij => by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      nlinarith) J
    (integrableOn_kθ_armGp hsn hKc hne (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (fun j hj => by
      obtain ⟨-, h1, h2⟩ := mem_cellIdx.1 hj
      have hj0 : (0 : ℝ) ≤ j * δ := by positivity
      constructor
      · rw [sub_zero]; exact max_le (by linarith) hj0
      · simp only [hU]; nlinarith)
  have hwiden := setIntegral_Ioc_widen_le (F := fun t => kθ θ (armGp θ K t)) (M := kBound θ R)
    (fun t => kθ_nonneg _ _) (fun t => kθ_armGp_le hsn hKc hne hR t)
    (intervalIntegrable_kθ_armGp hsn hKc hne) (L := L) (U := U) (e₁ := 0) (e₂ := 2 * δ)
    le_rfl (by positivity)
  have hdef := sum_defect_al_le (θ := θ) (K := K) hs.ω_pos hn0 J hJsub
  have hcard := card_mul_le hJsub (mul_nonneg hC₁0 (sq_nonneg δ))
  have hnδ : (n : ℝ) * δ = ω := natCast_mul_step hn0
  have hsum : ∑ j ∈ J, edgeLength K (al θ (j * δ)) ≤
      (∑ j ∈ J, ∫ t in Ioc ((j : ℝ) * δ) (j * δ + δ), kθ θ (armGp θ K t)) +
        ∑ j ∈ J, max (defectθ θ ω (uniformAngles ω n) K (al θ (j * δ))) 0 +
        J.card * (C₁ * δ ^ 2) := by
    rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hcell
  have hn2 : (n : ℝ) * (C₁ * δ ^ 2) = C₁ * ω * δ := by rw [← hnδ]; ring
  have hkB : 0 ≤ kBound θ R := (kθ_nonneg θ _).trans (kθ_armGp_le hsn hKc hne hR 0)
  calc (sigmaK K (Ioc x y)).toReal ≤ _ := hreal
    _ ≤ _ := hsum
    _ ≤ (∫ t in Ioc L U, kθ θ (armGp θ K t)) + totalDefectθ θ ω (uniformAngles ω n) K +
        (C₁ * ω + 2 * kBound θ R) * δ := by
      simp only [sub_zero] at hint hwiden
      nlinarith

/-- **The polygon bound on the `β`-side** (proof of Lemma 7.3.1, reflected). For a polygon cap
and `π/2 < x < y < α(ω) + π`,
`σ_K((x, y]) ≤ ∫_{x−π/2}^{min(y−π/2, ω)} k_θ(f⁻) + E_Θ(K) + C δ`. -/
theorem sigmaK_Ioc_le_be (h723 : Prop723Refl) (hs : Setup θ ω) (R : ℝ) :
    ∃ (C : ℝ) (N : ℕ), ∀ (n : ℕ) (K : Set ℝ²), N ≤ n → 1 < n →
      IsPolyCapθ θ ω (uniformAngles ω n) K → (∀ p ∈ K, ‖p‖ ≤ R) →
      ∀ x y : ℝ, π / 2 < x → x < y → y < al θ ω + π →
        (sigmaK K (Ioc x y)).toReal ≤
          (∫ t in Ioc (x - π / 2) (min (y - π / 2) ω), kθ θ (armFm θ K t)) +
            totalDefectθ θ ω (uniformAngles ω n) K + C * (ω / n) := by
  obtain ⟨C₀, N, hC⟩ := h723 θ ω hs R
  refine ⟨(max C₀ 0 + lipC θ R / sin θ) * ω + 2 * kBound θ R, N, ?_⟩
  intro n K hN hn hK hR x y hx hxy hy1
  have hsn := hs.sin_pos
  have hn0 : 0 < n := by omega
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have hR0 : 0 ≤ R := by obtain ⟨p, hp⟩ := hne; exact (norm_nonneg p).trans (hR p hp)
  set δ := ω / n with hδdef
  have hδ : 0 < δ := step_pos hs.ω_pos hn0
  have hbe : ∀ z, be z = π / 2 + z := fun z => by simp only [be]; ring
  set J := cellIdx (π / 2) δ x y n with hJdef
  have hJsub : J ⊆ Finset.Ioo 0 n := Finset.filter_subset _ _
  have hfirst : Ioc x (π / 2) = ∅ := Ioc_eq_empty (not_lt.2 hx.le)
  have hlast : sigmaK K (Ioc (π / 2 + ((n : ℝ) - 1) * δ) y) = 0 := by
    have := sigmaK_Ioc_be_last hs hn hK hy1; rwa [hbe] at this
  have hcells : ∀ j ∈ J, sigmaK K (Ioc (π / 2 + ((j : ℝ) - 1) * δ) (π / 2 + j * δ)) =
      ENNReal.ofReal (edgeLength K (be (j * δ))) := by
    intro j hj
    obtain ⟨⟨hj0, hjn⟩, -, -⟩ := mem_cellIdx.1 hj
    have := sigmaK_cell_be hs hn hK hj0 hjn.le
    rw [sigmaK_singleton hKc hne, hbe, hbe] at this
    rw [this, hbe]
  have hmeas : sigmaK K (Ioc x y) ≤
      ENNReal.ofReal (∑ j ∈ J, edgeLength K (be (j * δ))) := by
    calc sigmaK K (Ioc x y) ≤ sigmaK K (Ioc x (π / 2) ∪
          (⋃ j ∈ J, Ioc (π / 2 + ((j : ℝ) - 1) * δ) (π / 2 + j * δ)) ∪
          Ioc (π / 2 + ((n : ℝ) - 1) * δ) y) := measure_mono (Ioc_subset_cells hδ n)
      _ ≤ sigmaK K (Ioc x (π / 2)) +
          sigmaK K (⋃ j ∈ J, Ioc (π / 2 + ((j : ℝ) - 1) * δ) (π / 2 + j * δ)) +
          sigmaK K (Ioc (π / 2 + ((n : ℝ) - 1) * δ) y) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ 0 + ∑ j ∈ J, sigmaK K (Ioc (π / 2 + ((j : ℝ) - 1) * δ) (π / 2 + j * δ)) + 0 := by
        rw [hfirst, hlast, measure_empty]
        gcongr
        exact measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (∑ j ∈ J, edgeLength K (be (j * δ))) := by
        rw [zero_add, add_zero, ENNReal.ofReal_sum_of_nonneg
          (fun j _ => edgeLength_nonneg hKc hne _)]
        exact Finset.sum_congr rfl hcells
  have hreal : (sigmaK K (Ioc x y)).toReal ≤ ∑ j ∈ J, edgeLength K (be (j * δ)) :=
    ENNReal.toReal_le_of_le_ofReal
      (Finset.sum_nonneg fun j _ => edgeLength_nonneg hKc hne _) hmeas
  have hC' : ∀ t ∈ uniformAngles ω n, edgeLength K (be t) ≤ kθ θ (armFm θ K t) * (ω / n) +
      max (defectθ θ ω (uniformAngles ω n) K (be t)) 0 + max C₀ 0 * (ω / n) ^ 2 := by
    intro t ht
    have := hC n K hN hn hK hR t ht
    nlinarith [le_max_left C₀ 0, sq_nonneg (ω / n)]
  set C₁ := max C₀ 0 + lipC θ R / sin θ with hC₁
  have hC₁0 : 0 ≤ C₁ := by
    have : 0 ≤ lipC θ R := by unfold lipC; positivity
    have : 0 ≤ lipC θ R / sin θ := div_nonneg this hsn.le
    linarith [le_max_right C₀ 0]
  have hcell : ∀ j ∈ J, edgeLength K (be (j * δ)) ≤
      (∫ t in Ioc ((j : ℝ) * δ - δ) ((j : ℝ) * δ - δ + δ), kθ θ (armFm θ K t)) +
        max (defectθ θ ω (uniformAngles ω n) K (be (j * δ))) 0 + C₁ * δ ^ 2 := by
    intro j hj
    obtain ⟨⟨hj0, hjn⟩, -, -⟩ := mem_cellIdx.1 hj
    have := edgeLength_be_le_integral hs hn hK hR hC' hj0 hjn
    rw [sub_add_cancel]
    exact this
  set L := x - π / 2 with hL
  set U := min (y - π / 2) ω with hU
  have hint := sum_setIntegral_cells_le (F := fun t => kθ θ (armFm θ K t))
    (fun t => kθ_nonneg _ _) (δ := δ) (L := L - δ) (U := U + δ) (lo := fun j => j * δ - δ)
    (fun i j hij => by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      nlinarith) J
    (integrableOn_kθ_armFm hsn hKc hne (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (fun j hj => by
      obtain ⟨⟨_, hjn⟩, h1, h2⟩ := mem_cellIdx.1 hj
      have hjω : (j : ℝ) * δ ≤ ω := mul_step_le hs.ω_pos hn0 hjn.le
      constructor
      · simp only [hL]; linarith
      · simp only [hU, sub_add_cancel]
        rw [← min_add_add_right]
        exact le_min (by nlinarith) (by linarith))
  have hwiden := setIntegral_Ioc_widen_le (F := fun t => kθ θ (armFm θ K t)) (M := kBound θ R)
    (fun t => kθ_nonneg _ _) (fun t => kθ_armFm_le hsn hKc hne hR t)
    (intervalIntegrable_kθ_armFm hsn hKc hne) (L := L) (U := U) (e₁ := δ) (e₂ := δ)
    hδ.le hδ.le
  have hdef := sum_defect_be_le (θ := θ) (K := K) hs.ω_pos hn0 J hJsub
  have hcard := card_mul_le hJsub (mul_nonneg hC₁0 (sq_nonneg δ))
  have hnδ : (n : ℝ) * δ = ω := natCast_mul_step hn0
  have hsum : ∑ j ∈ J, edgeLength K (be (j * δ)) ≤
      (∑ j ∈ J, ∫ t in Ioc ((j : ℝ) * δ - δ) ((j : ℝ) * δ - δ + δ), kθ θ (armFm θ K t)) +
        ∑ j ∈ J, max (defectθ θ ω (uniformAngles ω n) K (be (j * δ))) 0 +
        J.card * (C₁ * δ ^ 2) := by
    rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hcell
  have hn2 : (n : ℝ) * (C₁ * δ ^ 2) = C₁ * ω * δ := by rw [← hnδ]; ring
  calc (sigmaK K (Ioc x y)).toReal ≤ _ := hreal
    _ ≤ _ := hsum
    _ ≤ (∫ t in Ioc L U, kθ θ (armFm θ K t)) + totalDefectθ θ ω (uniformAngles ω n) K +
        (C₁ * ω + 2 * kBound θ R) * δ := by
      nlinarith

/-! ## Step 3: the limit -/

/-- **Lemma 7.3.1 at continuity points, `α`-side.** For a defect limit `K` and continuity points
`−π/2 < x < y` of `σ_K` with `α(0) < y < α(ω)`,
`σ_K((x, y]) ≤ ∫_{max(x−α(0), 0)}^{y−α(0)} k_θ(g⁺_K)`. -/
theorem sigmaK_Ioc_le_al_limit (h723 : Prop723) (hs : Setup θ ω) (hK : IsDefectLimit θ ω K)
    {x y : ℝ} (hx : -(π / 2) < x) (hxy : x < y) (hy0 : al θ 0 < y) (hy1 : y < al θ ω)
    (hdx : edgeLength K x = 0) (hdy : edgeLength K y = 0) :
    (sigmaK K (Ioc x y)).toReal ≤
      ∫ t in Ioc (max (x - al θ 0) 0) (y - al θ 0), kθ θ (armGp θ K t) := by
  obtain ⟨n, Ks, hmono, hpow, hpoly, hlim, hdef⟩ := hK.approx
  have hKs : ∀ i, IsCompact (Ks i) := fun i => (hpoly i).1.isCompact
  have hKsne : ∀ i, (Ks i).Nonempty := fun i => (hpoly i).1.nonempty
  have hKc := hK.isCap.isCompact
  have hne := hK.isCap.nonempty
  obtain ⟨R, hRs⟩ := exists_eventually_norm_le hKs hKsne hKc hne hlim
  obtain ⟨C, N, hP1⟩ := sigmaK_Ioc_le_al h723 hs R
  have hnat : Tendsto (fun i => (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  have hδ : Tendsto (fun i => ω / (n i : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have herr : Tendsto (fun i => totalDefectθ θ ω (uniformAngles ω (n i)) (Ks i) +
      C * (ω / n i)) atTop (𝓝 0) := by
    simpa using hdef.add (hδ.const_mul C)
  have hab : max (x - al θ 0) 0 ≤ y - al θ 0 := max_le (by linarith) (by linarith)
  have h1 := tendsto_sigmaK_Ioc hKs hKsne hKc hne hlim hxy.le hdx hdy
  have h2 := tendsto_integral_kθ_armGp hKs hKsne hKc hne hlim hRs hs.sin_pos hab
  simp only [intervalIntegral.integral_of_le hab] at h2
  have h3 := h2.add herr
  rw [add_zero] at h3
  refine le_of_tendsto_of_tendsto h1 h3 ?_
  have hgap : 0 < al θ ω - y := by linarith
  filter_upwards [hRs, hmono.tendsto_atTop.eventually_ge_atTop N,
    hδ.eventually (gt_mem_nhds hgap)] with i hRi hNi hδi
  have hn1 := (hpow i).1
  have hlast : y ≤ al θ (((n i : ℝ) - 1) * (ω / n i)) := by
    have hn0 : (n i : ℝ) ≠ 0 := by exact_mod_cast (by omega : n i ≠ 0)
    have : ((n i : ℝ) - 1) * (ω / n i) = ω - ω / n i := by field_simp
    rw [this]; simp only [al] at hδi ⊢; linarith
  have := hP1 (n i) (Ks i) hNi hn1 (hpoly i) hRi x y hx hxy hy0 hlast
  linarith

/-- **Lemma 7.3.1 at continuity points, `β`-side.** For a defect limit `K` and continuity points
`π/2 < x < y < α(ω) + π` of `σ_K`, `σ_K((x, y]) ≤ ∫_{x−π/2}^{min(y−π/2, ω)} k_θ(f⁻_K)`. -/
theorem sigmaK_Ioc_le_be_limit (h723 : Prop723Refl) (hs : Setup θ ω) (hK : IsDefectLimit θ ω K)
    {x y : ℝ} (hx : π / 2 < x) (hxy : x < y) (hy1 : y < al θ ω + π)
    (hdx : edgeLength K x = 0) (hdy : edgeLength K y = 0) :
    (sigmaK K (Ioc x y)).toReal ≤
      ∫ t in Ioc (x - π / 2) (min (y - π / 2) ω), kθ θ (armFm θ K t) := by
  obtain ⟨n, Ks, hmono, hpow, hpoly, hlim, hdef⟩ := hK.approx
  have hKs : ∀ i, IsCompact (Ks i) := fun i => (hpoly i).1.isCompact
  have hKsne : ∀ i, (Ks i).Nonempty := fun i => (hpoly i).1.nonempty
  have hKc := hK.isCap.isCompact
  have hne := hK.isCap.nonempty
  obtain ⟨R, hRs⟩ := exists_eventually_norm_le hKs hKsne hKc hne hlim
  obtain ⟨C, N, hP1⟩ := sigmaK_Ioc_le_be h723 hs R
  have hnat : Tendsto (fun i => (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  have hδ : Tendsto (fun i => ω / (n i : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have herr : Tendsto (fun i => totalDefectθ θ ω (uniformAngles ω (n i)) (Ks i) +
      C * (ω / n i)) atTop (𝓝 0) := by
    simpa using hdef.add (hδ.const_mul C)
  set a := x - π / 2
  set b := max a (min (y - π / 2) ω) with hb
  have hab : a ≤ b := le_max_left _ _
  have hIoc : Ioc a (min (y - π / 2) ω) = Ioc a b := by
    rcases le_total a (min (y - π / 2) ω) with h | h
    · rw [hb, max_eq_right h]
    · rw [hb, max_eq_left h, Ioc_self, Ioc_eq_empty (not_lt.2 h)]
  rw [hIoc]
  have h1 := tendsto_sigmaK_Ioc hKs hKsne hKc hne hlim hxy.le hdx hdy
  have h2 := tendsto_integral_kθ_armFm hKs hKsne hKc hne hlim hRs hs.sin_pos hab
  simp only [intervalIntegral.integral_of_le hab] at h2
  have h3 := h2.add herr
  rw [add_zero] at h3
  refine le_of_tendsto_of_tendsto h1 h3 ?_
  filter_upwards [hRs, hmono.tendsto_atTop.eventually_ge_atTop N] with i hRi hNi
  have := hP1 (n i) (Ks i) hNi (hpow i).1 (hpoly i) hRi x y hx hxy hy1
  rw [hIoc] at this
  linarith

/-! ## Step 4: from intervals to measures -/

/-- `∫_{(a+c, b+c]} G(φ − c) dφ = ∫_{(a, b]} G` for the density measure. -/
theorem withDensity_Ioc_shift {G : ℝ → ℝ} (hG0 : ∀ t, 0 ≤ G t)
    (hGi : ∀ a b, IntervalIntegrable G volume a b) (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (volume.withDensity fun φ => ENNReal.ofReal (G (φ - c))) (Ioc (a + c) (b + c)) =
      ENNReal.ofReal (∫ t in Ioc a b, G t) := by
  rw [withDensity_apply _ measurableSet_Ioc]
  have hint : IntegrableOn (fun φ => G (φ - c)) (Ioc (a + c) (b + c)) :=
    ((hGi a b).comp_sub_right c).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun φ => hG0 _)]
  congr 1
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_right,
    add_sub_cancel_right, add_sub_cancel_right, intervalIntegral.integral_of_le hab]

/-- The density measure of a bounded density is finite on bounded intervals. -/
theorem withDensity_ne_top {G : ℝ → ℝ} {M : ℝ} (hGM : ∀ t, G t ≤ M) {S : Set ℝ}
    (hS : MeasurableSet S) (hSv : volume S ≠ ∞) :
    (volume.withDensity fun φ => ENNReal.ofReal (G φ)) S ≠ ∞ := by
  rw [withDensity_apply _ hS]
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in S, ENNReal.ofReal M) ?_
    (setLIntegral_mono measurable_const fun φ _ => ENNReal.ofReal_le_ofReal (hGM φ))
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSv

/-- **Proposition 7.3.2**, `α`-side measure bound: `dσ^α_K ≤ k_θ(g⁺) dt` on `[0, ω)`. -/
theorem sigma_al_le_of (h723 : Prop723) (hs : Setup θ ω) (hK : IsDefectLimit θ ω K) :
    (sigmaK K).restrict (Ico (π / 2 - θ) (al θ ω)) ≤
      (volume.restrict (Ico (π / 2 - θ) (al θ ω))).withDensity
        fun φ => ENNReal.ofReal (kθ θ (armGp θ K (φ - (π / 2 - θ)))) := by
  have hKc := hK.isCap.isCompact
  have hne := hK.isCap.nonempty
  have hsn := hs.sin_pos
  obtain ⟨R, -, hR⟩ := exists_radius hKc hne
  have := hs.θ_le; have := hs.θ_pos; have := hs.ω_pos
  set c := π / 2 - θ with hc
  have hc0 : al θ 0 = c := by simp only [al, hc]; ring
  have hcω : c < al θ ω := by simp only [al, hc]; linarith
  rw [← restrict_withDensity measurableSet_Ico]
  refine restrict_le_of_Ioc_le (e₀ := -(π / 2)) (e₁ := al θ ω)
    (D := {φ | edgeLength K φ ≠ 0}ᶜ) (by linarith [pi_pos]) (fun z hz => ⟨?_, hz.2⟩)
    (ne_top_of_le_ne_top (sigmaK_Ioc_ne_top hKc hne (c - 1) (al θ ω))
      (measure_mono fun z hz => ⟨by linarith [hz.1], hz.2.le⟩))
    (withDensity_ne_top (M := kBound θ R) (fun φ => kθ_armGp_le hsn hKc hne hR _)
      measurableSet_Ico (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
    ((countable_edgeLength_ne_zero hKc hne).dense_compl ℝ) ?_
  · linarith [hz.1, pi_pos]
  intro x hx y hy hx0 hxy hy1
  have hdx : edgeLength K x = 0 := by simpa using hx
  have hdy : edgeLength K y = 0 := by simpa using hy
  rcases le_or_gt y c with hyc | hyc
  · calc sigmaK K (Ioc x y ∩ Ico c (al θ ω)) ≤ sigmaK K {y} :=
          measure_mono fun z hz => le_antisymm hz.1.2 (hyc.trans hz.2.1)
      _ = 0 := by rw [sigmaK_singleton hKc hne, hdy, ENNReal.ofReal_zero]
      _ ≤ _ := bot_le
  have hP2 := sigmaK_Ioc_le_al_limit h723 hs hK hx0 hxy (by rwa [hc0]) hy1 hdx hdy
  rw [hc0] at hP2
  have hab : max (x - c) 0 ≤ y - c := max_le (by linarith) (by linarith)
  have hshift := withDensity_Ioc_shift (G := fun t => kθ θ (armGp θ K t))
    (fun t => kθ_nonneg _ _) (intervalIntegrable_kθ_armGp hsn hKc hne) c hab
  have hsub : Ioc (max (x - c) 0 + c) (y - c + c) ⊆ Ioc x y ∩ Ico c (al θ ω) := by
    intro z hz
    have h1 := hz.1; have h2 := hz.2
    rw [← max_add_add_right, sub_add_cancel, zero_add, max_lt_iff] at h1
    rw [sub_add_cancel] at h2
    exact ⟨⟨h1.1, h2⟩, ⟨h1.2.le, h2.trans_lt hy1⟩⟩
  calc sigmaK K (Ioc x y ∩ Ico c (al θ ω)) ≤ sigmaK K (Ioc x y) :=
        measure_mono inter_subset_left
    _ = ENNReal.ofReal (sigmaK K (Ioc x y)).toReal :=
        (ENNReal.ofReal_toReal (sigmaK_Ioc_ne_top hKc hne x y)).symm
    _ ≤ ENNReal.ofReal (∫ t in Ioc (max (x - c) 0) (y - c), kθ θ (armGp θ K t)) :=
        ENNReal.ofReal_le_ofReal hP2
    _ = _ := hshift.symm
    _ ≤ _ := measure_mono hsub

/-- **Proposition 7.3.2**, `β`-side measure bound: `dσ^β_K ≤ k_θ(f⁻) dt` on `(0, ω]`. -/
theorem sigma_be_le_of (h723 : Prop723Refl) (hs : Setup θ ω) (hK : IsDefectLimit θ ω K) :
    (sigmaK K).restrict (Ioc (π / 2) (be ω)) ≤
      (volume.restrict (Ioc (π / 2) (be ω))).withDensity
        fun φ => ENNReal.ofReal (kθ θ (armFm θ K (φ - π / 2))) := by
  have hKc := hK.isCap.isCompact
  have hne := hK.isCap.nonempty
  have hsn := hs.sin_pos
  obtain ⟨R, -, hR⟩ := exists_radius hKc hne
  have := hs.θ_le; have := hs.θ_pos; have := hs.ω_pos
  have hbe : be ω < al θ ω + π := by simp only [be, al]; linarith [pi_pos]
  rw [← restrict_withDensity measurableSet_Ioc]
  refine restrict_le_of_Ioc_le (e₀ := π / 2) (e₁ := al θ ω + π)
    (D := {φ | edgeLength K φ ≠ 0}ᶜ) (by simp only [al]; linarith [pi_pos])
    (fun z hz => ⟨hz.1, hz.2.trans_lt hbe⟩)
    (sigmaK_Ioc_ne_top hKc hne _ _)
    (withDensity_ne_top (M := kBound θ R) (fun φ => kθ_armFm_le hsn hKc hne hR _)
      measurableSet_Ioc (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    ((countable_edgeLength_ne_zero hKc hne).dense_compl ℝ) ?_
  intro x hx y hy hx0 hxy hy1
  have hdx : edgeLength K x = 0 := by simpa using hx
  have hdy : edgeLength K y = 0 := by simpa using hy
  have hP2 := sigmaK_Ioc_le_be_limit h723 hs hK hx0 hxy hy1 hdx hdy
  have hle : sigmaK K (Ioc x y ∩ Ioc (π / 2) (be ω)) ≤
      ENNReal.ofReal (∫ t in Ioc (x - π / 2) (min (y - π / 2) ω), kθ θ (armFm θ K t)) :=
    calc sigmaK K (Ioc x y ∩ Ioc (π / 2) (be ω)) ≤ sigmaK K (Ioc x y) :=
          measure_mono inter_subset_left
      _ = ENNReal.ofReal (sigmaK K (Ioc x y)).toReal :=
          (ENNReal.ofReal_toReal (sigmaK_Ioc_ne_top hKc hne x y)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hP2
  refine hle.trans ?_
  rcases le_or_gt (x - π / 2) (min (y - π / 2) ω) with hab | hab
  · have hshift := withDensity_Ioc_shift (G := fun t => kθ θ (armFm θ K t))
      (fun t => kθ_nonneg _ _) (intervalIntegrable_kθ_armFm hsn hKc hne) (π / 2) hab
    rw [← hshift]
    refine measure_mono fun z hz => ?_
    have h1 := hz.1; have h2 := hz.2
    rw [sub_add_cancel] at h1
    rw [← min_add_add_right, sub_add_cancel, le_min_iff] at h2
    refine ⟨⟨h1, h2.1⟩, ⟨hx0.trans h1, ?_⟩⟩
    have := h2.2; simp only [be]; linarith
  · rw [Ioc_eq_empty (not_lt.2 hab.le), setIntegral_empty, ENNReal.ofReal_zero]
    exact bot_le

end SideLimit

/-- **Proposition 7.3.2**, the measure bounds ("Limit of the side bounds"), from the discrete
inequality Proposition 7.2.3 for the polygon caps and for their reflections. -/
theorem prop732Sigma_of (h723 : Prop723) (h723r : Prop723Refl) : Prop732Sigma :=
  fun _ _ _ hs hK => ⟨SideLimit.sigma_al_le_of h723 hs hK, SideLimit.sigma_be_le_of h723r hs hK⟩

end AngledSofa.Acute
