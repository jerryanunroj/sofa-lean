import SofaProof.Acute.PolyMax
import Sofa.BalancedMax

/-!
# Balanced maximum caps (Section 6.6: Lemma 6.6.2, Theorem 6.6.3)

The port of sofa-formal's `Sofa/BalancedMax.lean` (Baek's Theorems 3.5.2, 3.5.4 and 3.5.5) to
the angled hallway, for `0 < ω ≤ θ ≤ π/2`.

* `IsCapθ.isBounded_nicheθ`: the niche of an ω-cap is bounded.
* `IsCapθ.areaθ_le_polyAreaθ`, `isPolyCap_polyCapθ`: **Proposition 6.2.2**.
* `isCap_of_tendstoθ`, `eventually_mem_polyNicheθ`: **Lemma 6.6.2**.
* `thm663a`, `thm663aMirror`, `thm663b`, `thm663c`, `thm663cLim`: **Theorem 6.6.3**.
-/

noncomputable section

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace

namespace AngledSofa.Acute

variable {θ ω : ℝ} {Θ : Finset ℝ} {K : Set ℝ²}

/-! ## Caps: membership and the bounded niche -/

theorem IsCapθ.mem_iff (hK : IsCapθ θ ω K) {p : ℝ²} :
    p ∈ K ↔ ∀ φ ∈ capN θ ω, ⟪p, u φ⟫ ≤ supportFn K φ := by
  conv_lhs => rw [hK.eq_iInter]
  simp only [mem_iInter₂, hpLe, mem_ofPred_eq]

/-- `sin θ = sin t cos(θ − t) + sin(θ − t) cos t`. -/
theorem sin_eq_split (θ t : ℝ) : sin θ = sin t * cos (θ - t) + sin (θ - t) * cos t := by
  have := sin_add t (θ - t)
  rw [add_sub_cancel] at this
  linarith [this, mul_comm (cos t) (sin (θ - t))]

/-- The niche of an ω-cap is bounded: a point of a wedge `W_K(t)` in the fan has
`|x| ≤ Rπ/2` and `0 ≤ y ≤ Rπ/(2 sin θ)`, where `K` lies in the ball of radius `R` (the support
function is `R`-Lipschitz and `h(α(ω)) = h(β(0)) = 1`). -/
theorem IsCapθ.nicheθ_subset_closedBall (hs : Setup θ ω) (hK : IsCapθ θ ω K) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) :
    nicheθ θ ω K ⊆ Metric.closedBall (0 : ℝ²) (R * π / 2 + R * π / (2 * sin θ)) := by
  obtain ⟨q₀, hq₀⟩ := hK.nonempty
  have hR0 : 0 ≤ R := le_trans (norm_nonneg q₀) (hR q₀ hq₀)
  have hsθ := hs.sin_pos
  rintro p ⟨hfan, hU⟩
  obtain ⟨t, ⟨ht0, htω⟩, hw⟩ := mem_iUnion₂.1 hU
  have hA := hw.1
  have hB := hw.2
  simp only [hpLt, mem_ofPred_eq] at hA hB
  have hLa := abs_supportFn_sub_le hK.isCompact hK.nonempty hR (al θ t) (al θ ω)
  have hLb := abs_supportFn_sub_le hK.isCompact hK.nonempty hR (be t) (be 0)
  rw [hK.supp_end, al_sub_al, abs_sub_comm t ω, abs_of_pos (a := ω - t) (by linarith)] at hLa
  rw [show be t - be 0 = t by simp only [be]; ring, abs_of_pos (a := t) ht0,
    show supportFn K (be 0) = 1 by rw [be_zero]; exact hK.supp_top] at hLb
  rw [inner_u_al] at hA
  rw [inner_u_be] at hB
  have hp1 : 0 ≤ p 1 := hfan.1
  have hθt0 : 0 < θ - t := by linarith [hs.ω_le]
  have hθt1 : θ - t ≤ π / 2 := by linarith [hs.θ_le]
  have ht1 : t ≤ π / 2 := by linarith [hs.θ_le, hs.ω_le]
  have hcγ : 0 ≤ cos (θ - t) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθt1⟩
  have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ht1⟩
  have hsγ := mul_le_sin hθt0.le hθt1
  have hst := mul_le_sin ht0.le ht1
  have hsγ0 : 0 < sin (θ - t) := Real.sin_pos_of_pos_of_lt_pi hθt0 (by linarith [pi_pos])
  have hst0 : 0 < sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hpi := pi_pos
  -- `x ≤ Rπ/2`
  have hx1 : p 0 ≤ R * π / 2 := by
    have h1 : p 0 * sin (θ - t) < R * (θ - t) := by
      have h3 := (abs_le.1 hLa).2
      have h4 : R * (ω - t) ≤ R * (θ - t) := mul_le_mul_of_nonneg_left (by linarith [hs.ω_le]) hR0
      linarith [mul_nonneg hp1 hcγ]
    have h2 : R * (θ - t) ≤ R * π / 2 * sin (θ - t) := by
      have : θ - t ≤ π / 2 * sin (θ - t) := by
        have := mul_le_mul_of_nonneg_left hsγ (by positivity : (0 : ℝ) ≤ π / 2)
        rwa [← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp, one_mul] at this
      nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hsγ0]
  -- `−x ≤ Rπ/2`
  have hx2 : -p 0 ≤ R * π / 2 := by
    have h1 : -p 0 * sin t < R * t := by
      have h3 := (abs_le.1 hLb).2
      linarith [mul_nonneg hp1 hct]
    have h2 : R * t ≤ R * π / 2 * sin t := by
      have : t ≤ π / 2 * sin t := by
        have := mul_le_mul_of_nonneg_left hst (by positivity : (0 : ℝ) ≤ π / 2)
        rwa [← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp, one_mul] at this
      nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hst0]
  -- `y ≤ Rπ/(2 sin θ)`
  have hy : p 1 ≤ R * π / (2 * sin θ) := by
    have e := sin_eq_split θ t
    have hA' : p 0 * sin (θ - t) + p 1 * cos (θ - t) < R * (ω - t) := by
      linarith [abs_le.1 hLa]
    have hB' : -(p 0 * sin t) + p 1 * cos t < R * t := by linarith [abs_le.1 hLb]
    have key : p 1 * sin θ ≤ R * (ω - t) + R * t := by
      have h1 := mul_le_mul_of_nonneg_left hA'.le hst0.le
      have h2 := mul_le_mul_of_nonneg_left hB'.le hsγ0.le
      have h3 : sin t * (R * (ω - t)) ≤ R * (ω - t) := by
        nlinarith [sin_le_one t, mul_nonneg hR0 (by linarith : (0 : ℝ) ≤ ω - t)]
      have h4 : sin (θ - t) * (R * t) ≤ R * t := by
        nlinarith [sin_le_one (θ - t), mul_nonneg hR0 ht0.le]
      rw [e]
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hs.ω_le_pi_div_two]
  rw [mem_closedBall_zero_iff]
  exact norm_le_add_of_abs_coord_le (abs_le.2 ⟨by linarith, hx1⟩)
    (abs_le.2 ⟨by linarith [hpi, div_nonneg (mul_nonneg hR0 hpi.le) (by positivity :
      (0 : ℝ) ≤ 2 * sin θ)], hy⟩)

theorem IsCapθ.isBounded_nicheθ (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    Bornology.IsBounded (nicheθ θ ω K) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isCompact.isBounded
  exact (Metric.isBounded_closedBall).subset (hK.nicheθ_subset_closedBall hs hR)

theorem IsCapθ.volume_nicheθ_ne_top (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    volume (nicheθ θ ω K) ≠ ⊤ :=
  (hK.isBounded_nicheθ hs).measure_lt_top.ne

/-! ## Proposition 6.2.2: the polygon cap of a cap -/

section PolyHull

theorem polyCapθ_congr {A B : Set ℝ²}
    (h : ∀ s ∈ diamondθFin θ ω Θ, supportFn A s = supportFn B s) :
    polyCapθ θ ω Θ A = polyCapθ θ ω Θ B := by
  simp only [polyCapθ, QplusSθ]
  congr 1
  exact iInter₂_congr fun t ht => by
    rw [h _ (al_mem_diamondθFin ht), h _ (be_mem_diamondθFin ht)]

theorem polyNicheθ_congr {A B : Set ℝ²}
    (h : ∀ s ∈ diamondθFin θ ω Θ, supportFn A s = supportFn B s) :
    polyNicheθ θ ω Θ A = polyNicheθ θ ω Θ B := by
  simp only [polyNicheθ, wedgeS]
  congr 1
  exact iUnion₂_congr fun t ht => by
    rw [h _ (al_mem_diamondθFin ht), h _ (be_mem_diamondθFin ht)]

theorem polyAreaθ_congr {A B : Set ℝ²}
    (h : ∀ s ∈ diamondθFin θ ω Θ, supportFn A s = supportFn B s) :
    polyAreaθ θ ω Θ A = polyAreaθ θ ω Θ B := by
  rw [polyAreaθ, polyAreaθ, polyCapθ_congr h, polyNicheθ_congr h]

variable (hP : PolySetupθ θ ω Θ)
include hP

theorem isCompact_polyCapθ (hK : IsCapθ θ ω K) : IsCompact (polyCapθ θ ω Θ K) := by
  rw [polyCapθ_eq_capHθ hP hK]; exact isCompact_capHθ hP _

theorem supportFn_polyCapθ (hK : IsCapθ θ ω K) {s : ℝ} (hs : s ∈ diamondθFin θ ω Θ) :
    supportFn (polyCapθ θ ω Θ K) s = supportFn K s := by
  refine le_antisymm ?_ (supportFn_mono (isCompact_polyCapθ hP hK) hK.nonempty
    (hK.subset_polyCapθ Θ) s)
  have hne : (capHθ θ ω Θ (supportFn K)).Nonempty := by
    rw [← polyCapθ_eq_capHθ hP hK]; exact hK.nonempty.mono (hK.subset_polyCapθ Θ)
  rw [polyCapθ_eq_capHθ hP hK]
  exact supportFn_capH_leθ hP _ hs hne

/-- **Proposition 6.2.2**: the polygon cap `C_Θ(K)` of an ω-cap is a polygon cap. -/
theorem isPolyCap_polyCapθ (hK : IsCapθ θ ω K) : IsPolyCapθ θ ω Θ (polyCapθ θ ω Θ K) := by
  have hsub : K ⊆ capHθ θ ω Θ (supportFn K) := by
    rw [← polyCapθ_eq_capHθ hP hK]; exact hK.subset_polyCapθ Θ
  rw [polyCapθ_eq_capHθ hP hK]
  refine isPolyCap_capHθ hP hK.supp_end hK.supp_top ?_ ?_
  · intro s _
    obtain ⟨q, hq, hval⟩ := exists_supportFn_eq hK.isCompact hK.nonempty s
    exact ⟨q, hsub hq, hval⟩
  · intro s hs
    obtain ⟨q, hq, hval⟩ := exists_lower_pointθ hK hs
    exact ⟨q, hsub hq, hval⟩

/-- **Proposition 6.2.2**: `A(K) ≤ A_Θ(K) = A_Θ(C_Θ(K))`. -/
theorem IsCapθ.areaθ_le_polyAreaθ (hK : IsCapθ θ ω K) : areaθ θ ω K ≤ polyAreaθ θ ω Θ K := by
  have hC : volume (polyCapθ θ ω Θ K) ≠ ⊤ := (isCompact_polyCapθ hP hK).measure_lt_top.ne
  have hN : volume (nicheθ θ ω K) ≠ ⊤ := hK.volume_nicheθ_ne_top hP.setup
  have h1 : (volume K).toReal ≤ (volume (polyCapθ θ ω Θ K)).toReal :=
    ENNReal.toReal_mono hC (measure_mono (hK.subset_polyCapθ Θ))
  have h2 : (volume (polyNicheθ θ ω Θ K)).toReal ≤ (volume (nicheθ θ ω K)).toReal :=
    ENNReal.toReal_mono hN (measure_mono (polyNicheθ_subset_nicheθ hP.angles K))
  rw [areaθ, polyAreaθ]
  linarith

theorem polyAreaθ_polyCapθ (hK : IsCapθ θ ω K) :
    polyAreaθ θ ω Θ (polyCapθ θ ω Θ K) = polyAreaθ θ ω Θ K :=
  polyAreaθ_congr fun _ hs => supportFn_polyCapθ hP hK hs

theorem IsPolyCapθ.polyCapθ_eq (hK : IsPolyCapθ θ ω Θ K) : polyCapθ θ ω Θ K = K := by
  rw [polyCapθ_eq_capHθ hP hK.1, capH_supportFnθ hP hK]

/-- A polygon cap equals its own polygon cap, so its volume dominates `A_Θ`. -/
theorem polyAreaθ_le_volume (hK : IsPolyCapθ θ ω Θ K) :
    polyAreaθ θ ω Θ K ≤ (volume K).toReal := by
  simp only [polyAreaθ, IsPolyCapθ.polyCapθ_eq hP hK]
  have : 0 ≤ (volume (polyNicheθ θ ω Θ K)).toReal := ENNReal.toReal_nonneg
  linarith

theorem ofReal_le_volume_of_polyAreaθ (hK : IsPolyCapθ θ ω Θ K) {c : ℝ}
    (hc : c ≤ polyAreaθ θ ω Θ K) : ENNReal.ofReal c ≤ volume K := by
  rw [ENNReal.ofReal_le_iff_le_toReal hK.1.isCompact.measure_lt_top.ne]
  exact hc.trans (polyAreaθ_le_volume hP hK)

end PolyHull

/-! ## A lower bound for the area of the starting cap -/

section Square

variable (hP : PolySetupθ θ ω Θ)
include hP

lemma quarter_le_areaH_oneθ : (1 : ℝ) / 4 ≤ areaHθ θ ω Θ hP.nonempty (fun _ => 1) := by
  set h : ℝ → ℝ := fun _ => 1 with hh
  have hfloor : ∀ x, 0 ≤ x → floorFθ θ ω h x = 0 := by
    intro x hx
    refine le_antisymm ((Finset.sup'_le_iff _ _).2 fun s hs => ?_) ?_
    · have hsin := hP.sin_pos_fan hs
      have hcos : 0 ≤ cos s := by
        rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
        · rw [cos_al_eq]
          exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hP.setup.ω_le])
            (by linarith [hP.setup.θ_le, hP.setup.ω_pos, pi_pos])
        · rw [cos_pi_div_two]
      rw [hh, lineFn, sub_self, div_nonpos_iff]
      right
      exact ⟨by nlinarith, hsin.le⟩
    · refine le_trans (le_of_eq ?_)
        (Finset.le_sup' (fun s => lineFn s (h s - 1) x) (pi_div_two_mem_fanθFin θ ω))
      rw [hh, lineFn, sub_self, cos_pi_div_two, sin_pi_div_two]
      ring
  have hroof : ∀ x, 0 ≤ x → x ≤ 1 / 2 → (1 : ℝ) / 2 ≤ roofUθ θ ω Θ h x := by
    intro x hx0 hx1
    rw [roofUθ, Finset.le_inf'_iff]
    intro s hs
    have hsin := hP.sin_pos hs
    have hcos : cos s ≤ 1 := cos_le_one s
    rw [hh, lineFn, le_div_iff₀ hsin]
    nlinarith [sin_le_one s, mul_le_mul_of_nonneg_left hcos hx0]
  have hintU := integrable_posPart_Uθ hP h
  have hnR : ∀ x, max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0 = 0 := by
    intro x
    have hempty := nicheH_one_eq_emptyθ hP
    by_contra hne
    have hpos : 0 < roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x := by
      rcases lt_or_ge (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0 with hlt | hge
      · exact absurd (max_eq_right hlt.le) hne
      · rcases eq_or_lt_of_le hge with heq | hlt
        · exact absurd (max_eq_right (le_of_eq heq.symm)) hne
        · exact hlt
    have : pt x (floorFθ θ ω h x) ∈ nicheHθ θ ω Θ hP.nonempty h := by
      constructor
      · rw [pt_zero, pt_one]
      · rw [pt_zero, pt_one]; linarith
    rw [hempty] at this
    exact this
  have hlow : ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      (1 : ℝ) / 2 ≤ max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0 := by
    rintro x ⟨hx0, hx1⟩
    refine le_trans ?_ (le_max_left _ _)
    rw [hfloor x hx0, sub_zero]
    exact hroof x hx0 hx1
  have h1 : (∫ _x in Icc (0:ℝ) (1/2), (1:ℝ)/2) ≤
      ∫ x in Icc (0:ℝ) (1/2), max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0 :=
    setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hintU.integrableOn
      measurableSet_Icc hlow
  have h2 : (∫ x in Icc (0:ℝ) (1/2), max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0) ≤
      ∫ x, max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0 :=
    setIntegral_le_integral hintU (Eventually.of_forall fun x => le_max_right _ _)
  have hareaeq : areaHθ θ ω Θ hP.nonempty h =
      ∫ x, max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0 := by
    rw [areaHθ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [areaIntegrandθ, hnR x, sub_zero]
  rw [hareaeq]
  refine le_trans (le_of_eq ?_) (le_trans h1 h2)
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by norm_num : (0:ℝ) ≤ 1/2 - 0),
    smul_eq_mul]
  norm_num

lemma quarter_le_polyArea_oneθ :
    (1 : ℝ) / 4 ≤ polyAreaθ θ ω Θ (capHθ θ ω Θ (fun _ => 1)) := by
  have hK₁ : IsPolyCapθ θ ω Θ (capHθ θ ω Θ (fun _ => 1)) := isPolyCap_oneθ hP
  refine le_trans (quarter_le_areaH_oneθ hP) ?_
  rw [polyAreaθ_eq_areaHθ hP hK₁.1]
  exact areaH_le_areaH_supportFnθ hP rfl rfl hK₁

end Square

/-! ## Lemma 6.6.2: Hausdorff limits of caps -/

section Limit

/-- **Lemma 6.6.2**, first part: a Hausdorff limit of ω-caps with positive volume is an
ω-cap. -/
theorem isCap_of_tendstoθ {Ks : ℕ → Set ℝ²} {L : Set ℝ²}
    (hKcap : ∀ i, IsCapθ θ ω (Ks i)) (hLc : IsCompact L) (hLne : L.Nonempty)
    (hLconv : Convex ℝ L) (hLvol : volume L ≠ 0)
    (htend : Tendsto (fun i => Metric.hausdorffDist (Ks i) L) atTop (𝓝 0)) :
    IsCapθ θ ω L := by
  have hconv : ∀ s : ℝ, Tendsto (fun i => supportFn (Ks i) s) atTop (𝓝 (supportFn L s)) := by
    intro s
    have hb : ∀ i, |supportFn (Ks i) s - supportFn L s| ≤ Metric.hausdorffDist (Ks i) L :=
      fun i => abs_supportFn_sub_le_hausdorffDist (hKcap i).isCompact hLc
        (hKcap i).nonempty hLne s
    have := squeeze_zero_norm' (Eventually.of_forall fun i => by
      rw [Real.norm_eq_abs]; exact hb i) htend
    exact tendsto_sub_nhds_zero_iff.1 this
  have hval : ∀ (s c : ℝ), (∀ i, supportFn (Ks i) s = c) → supportFn L s = c := by
    intro s c hs
    have hts := hconv s
    simp only [hs] at hts
    exact tendsto_nhds_unique hts tendsto_const_nhds
  -- an interior point of `L`
  have hint : (interior L).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hspan : affineSpan ℝ L ≠ ⊤ := by
      intro hh
      rw [← Set.not_nonempty_iff_eq_empty] at hemp
      exact hemp (hLconv.interior_nonempty_iff_affineSpan_eq_top.2 hh)
    exact hLvol (measure_mono_null (subset_affineSpan ℝ L)
      (Measure.addHaar_affineSubspace volume _ hspan))
  obtain ⟨q, hq⟩ := hint
  obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.1 isOpen_interior q hq
  have hmargin : ∀ s : ℝ, ⟪q, u s⟫ + δ / 2 ≤ supportFn L s := by
    intro s
    have hmem : q + (δ / 2) • u s ∈ L := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, show q + (δ / 2) • u s - q = (δ / 2) • u s by abel,
        norm_smul, norm_u, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hle := le_supportFn hLc hmem s
    rw [inner_add_left, real_inner_smul_left, inner_u_u_eq_cos, sub_self, cos_zero,
      mul_one] at hle
    linarith
  refine ⟨hLconv, hLc, hLne, hval _ _ fun i => (hKcap i).supp_end,
    hval _ _ fun i => (hKcap i).supp_top,
    hval _ _ fun i => (hKcap i).supp_end_pi,
    hval _ _ fun i => (hKcap i).supp_floor, ?_⟩
  refine subset_antisymm (fun p hp => mem_iInter₂.2 fun s _ => le_supportFn hLc hp s) ?_
  intro p hp
  rw [mem_iInter₂] at hp
  simp only [hpLe, mem_ofPred_eq] at hp
  -- the points `p_λ` on the segment toward `q`
  set pl : ℕ → ℝ² := fun m => (1 - 1 / ((m : ℝ) + 1)) • p + (1 / ((m : ℝ) + 1)) • q with hpldef
  have hmem : ∀ m : ℕ, pl m ∈ L := by
    intro m
    set l : ℝ := 1 / ((m : ℝ) + 1) with hl
    have hl0 : 0 < l := by positivity
    have hl1 : l ≤ 1 := by
      rw [hl, div_le_one (by positivity)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hmarg : ∀ s ∈ capN θ ω, ⟪pl m, u s⟫ ≤ supportFn L s - l * (δ / 2) := by
      intro s hs
      have h1 := hp s hs
      have h2 := hmargin s
      rw [hpldef]
      simp only [inner_add_left, real_inner_smul_left]
      nlinarith [hl0, hl1]
    have hmemi : ∀ᶠ i in atTop, pl m ∈ Ks i := by
      filter_upwards [htend.eventually (eventually_lt_nhds
        (by positivity : (0:ℝ) < l * (δ / 2)))] with i hi
      rw [(hKcap i).mem_iff]
      intro s hs
      have h1 : |supportFn (Ks i) s - supportFn L s| ≤ Metric.hausdorffDist (Ks i) L :=
        abs_supportFn_sub_le_hausdorffDist (hKcap i).isCompact hLc (hKcap i).nonempty hLne s
      have h2 := hmarg s hs
      have h3 := abs_le.1 h1
      linarith [h3.1, h3.2]
    have hinf : Metric.infDist (pl m) L ≤ 0 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [hmemi] with i hi
      exact Metric.infDist_le_hausdorffDist_of_mem hi
        (hausdorffEDist_ne_top_of_isCompact (hKcap i).isCompact hLc (hKcap i).nonempty hLne)
    have : Metric.infDist (pl m) L = 0 := le_antisymm hinf Metric.infDist_nonneg
    exact (hLc.isClosed.mem_iff_infDist_zero hLne).2 this
  have htendp : Tendsto pl atTop (𝓝 p) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).smul (tendsto_const_nhds (x := p))
    have h3 := h1.smul (tendsto_const_nhds (x := q))
    have h4 := h2.add h3
    rw [hpldef]
    simpa using h4
  exact hLc.isClosed.mem_of_tendsto htendp (Eventually.of_forall hmem)

/-- **Lemma 6.6.2**, second part: every point of the niche of the limit cap eventually lies in
the polygon niches. -/
theorem eventually_mem_polyNicheθ {Ks : ℕ → Set ℝ²} {ns : ℕ → ℕ}
    (hω0 : 0 < ω) (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsc : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty)
    (hns : Tendsto ns atTop atTop)
    (hlim : Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0))
    {p : ℝ²} (hp : p ∈ nicheθ θ ω K) :
    ∀ᶠ i in atTop, p ∈ polyNicheθ θ ω (uniformAngles ω (ns i)) (Ks i) := by
  obtain ⟨hfan, hU⟩ := hp
  obtain ⟨t, ht, hQ⟩ := mem_iUnion₂.1 hU
  have hQ1 := hQ.1
  have hQ2 := hQ.2
  simp only [hpLt, mem_ofPred_eq] at hQ1 hQ2
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hKc.isBounded
  obtain ⟨q₀, hq₀⟩ := hKne
  have hR0 : 0 ≤ R := le_trans (norm_nonneg q₀) (hR q₀ hq₀)
  set g : ℝ := min (supportFn K (al θ t) - 1 - ⟪p, u (al θ t)⟫)
      (supportFn K (be t) - 1 - ⟪p, u (be t)⟫) with hg
  have hg0 : 0 < g := lt_min (by linarith) (by linarith)
  set C : ℝ := ‖p‖ + R + 1 with hC
  have hC0 : 0 < C := by rw [hC]; positivity
  set ε : ℝ := g / (2 * C) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  filter_upwards [hns.eventually (eventually_exists_mem_uniformAngles hω0 ht.1 ht.2 hε0),
    hlim.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < g / 2))] with i hi hd
  obtain ⟨t', ht'mem, ht'gt, ht'lt⟩ := hi
  have step : ∀ s : ℝ, g ≤ supportFn K s - 1 - ⟪p, u s⟫ →
      ⟪p, u (s + (t' - t))⟫ < supportFn (Ks i) (s + (t' - t)) - 1 := by
    intro s hs
    have hdiff : |s + (t' - t) - s| = t' - t := by
      rw [show s + (t' - t) - s = t' - t by ring, abs_of_pos (by linarith)]
    have h1 : |⟪p, u (s + (t' - t))⟫ - ⟪p, u s⟫| ≤ ‖p‖ * |s + (t' - t) - s| := by
      have e : ⟪p, u (s + (t' - t))⟫ - ⟪p, u s⟫ = ⟪p, u (s + (t' - t)) - u s⟫ := by
        rw [inner_sub_right]
      rw [e]
      calc |⟪p, u (s + (t' - t)) - u s⟫| ≤ ‖p‖ * ‖u (s + (t' - t)) - u s‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖p‖ * |s + (t' - t) - s| :=
            mul_le_mul_of_nonneg_left (norm_u_sub_u_le _ _) (norm_nonneg p)
    have h2 : |supportFn K (s + (t' - t)) - supportFn K s| ≤ R * |s + (t' - t) - s| :=
      abs_supportFn_sub_le hKc ⟨q₀, hq₀⟩ hR _ _
    have h3 : |supportFn (Ks i) (s + (t' - t)) - supportFn K (s + (t' - t))| ≤
        Metric.hausdorffDist (Ks i) K :=
      abs_supportFn_sub_le_hausdorffDist (hKsc i) hKc (hKsne i) ⟨q₀, hq₀⟩ _
    rw [hdiff] at h1 h2
    have hkey : (‖p‖ + R) * (t' - t) ≤ g / 2 := by
      have h4 : (‖p‖ + R) * (t' - t) ≤ C * ε :=
        mul_le_mul (by rw [hC]; linarith) ht'lt.le (by linarith) hC0.le
      have h5 : C * ε = g / 2 := by rw [hε]; field_simp
      linarith
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    have a3 := abs_le.1 h3
    nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  refine ⟨hfan, mem_iUnion₂.2 ⟨t', ht'mem, ?_, ?_⟩⟩
  · have hst := step (al θ t) (by rw [hg]; exact min_le_left _ _)
    rwa [show al θ t + (t' - t) = al θ t' by simp only [al]; ring] at hst
  · have hst := step (be t) (by rw [hg]; exact min_le_right _ _)
    rwa [show be t + (t' - t) = be t' by simp only [be]; ring] at hst

/-- **Lemma 6.6.2**, third part (`limsup A_{Θ_i}(K_i) ≤ A(K)`): for polygon caps `K_i` on
refining meshes converging to an ω-cap `K`, eventually `A_{Θ_i}(K_i) ≤ A(K) + ε`. -/
theorem eventually_polyAreaθ_le (hs : Setup θ ω) (hK : IsCapθ θ ω K) {n : ℕ → ℕ}
    {Ks : ℕ → Set ℝ²} (hmono : StrictMono n) (hn : ∀ i, 1 < n i)
    (hKs : ∀ i, IsPolyCapθ θ ω (uniformAngles ω (n i)) (Ks i))
    (hlim : Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, polyAreaθ θ ω (uniformAngles ω (n i)) (Ks i) ≤ areaθ θ ω K + ε := by
  have hP : ∀ i, PolySetupθ θ ω (uniformAngles ω (n i)) :=
    fun i => ⟨hs, uniformAngles_isAngleSet hs.ω_pos (hn i)⟩
  have hKsc : ∀ i, IsCapθ θ ω (Ks i) := fun i => (hKs i).1
  have hNfin : volume (nicheθ θ ω K) ≠ ⊤ := hK.volume_nicheθ_ne_top hs
  have hNsfin : ∀ i, volume (polyNicheθ θ ω (uniformAngles ω (n i)) (Ks i)) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ((hKsc i).volume_nicheθ_ne_top hs)
      (measure_mono (polyNicheθ_subset_nicheθ (hP i).angles (Ks i)))
  have hU := eventually_volume_le_of_tendsto_hausdorffDist (fun i => (hKsc i).isCompact)
    (fun i => (hKsc i).nonempty) hK.isCompact hK.nonempty hlim (half_pos hε)
  have hN := eventually_le_volume_of_eventually_mem (Ns := fun i =>
      polyNicheθ θ ω (uniformAngles ω (n i)) (Ks i)) hNfin hNsfin
    (fun p hp => eventually_mem_polyNicheθ hs.ω_pos hK.isCompact hK.nonempty
      (fun i => (hKsc i).isCompact) (fun i => (hKsc i).nonempty) hmono.tendsto_atTop hlim hp)
    (half_pos hε)
  filter_upwards [hU, hN] with i hi1 hi2
  rw [polyAreaθ, IsPolyCapθ.polyCapθ_eq (hP i) (hKs i), areaθ]
  linarith

/-- For maximum polygon caps, `A(K) ≤ A_{Θ}(K_Θ)` (Proposition 6.2.2 and maximality). -/
theorem areaθ_le_polyAreaθ_of_max (hP : PolySetupθ θ ω Θ) {K' : Set ℝ²}
    (hK' : IsCapθ θ ω K') (hK : IsMaxPolyCapθ θ ω Θ K) : areaθ θ ω K' ≤ polyAreaθ θ ω Θ K := by
  refine (hK'.areaθ_le_polyAreaθ hP).trans ?_
  rw [← polyAreaθ_polyCapθ hP hK']
  exact hK.2.2 _ (isPolyCap_polyCapθ hP hK')

end Limit

/-! ## Theorem 6.6.3 -/

section Thm663

/-- **Theorem 6.6.3(a)** (Baek's Theorem 3.5.2), existence: for `0 < ω ≤ θ ≤ π/2` a balanced
maximum ω-cap exists. -/
theorem exists_isBalancedMaxCapθ (hs : Setup θ ω) : ∃ K, IsBalancedMaxCapθ θ ω K := by
  classical
  have hω0 := hs.ω_pos
  have hn1 : ∀ i : ℕ, 1 < 2 ^ (i + 1) := by
    intro i
    calc (1 : ℕ) < 2 := one_lt_two
      _ = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : ∀ i : ℕ, PolySetupθ θ ω (uniformAngles ω (2 ^ (i + 1))) :=
    fun i => ⟨hs, uniformAngles_isAngleSet hω0 (hn1 i)⟩
  choose Ks hKs using fun i : ℕ => exists_isMaxPolyCapθ (hP i)
  have harea : ∀ i, (1 : ℝ) / 4 ≤ polyAreaθ θ ω (uniformAngles ω (2 ^ (i + 1))) (Ks i) :=
    fun i => le_trans (quarter_le_polyArea_oneθ (hP i))
      ((hKs i).2.2 _ (isPolyCap_oneθ (hP i)))
  obtain ⟨R, hR0, hRball⟩ :=
    exists_ballθ hs (by positivity : (0 : ℝ) < ω / 2) (by linarith : ω / 2 < ω)
  have hball : ∀ i, Ks i ⊆ Metric.closedBall (0 : ℝ²) R := fun i =>
    hRball _ (hP i) (half_mem_uniformAngles hω0 i) _ (hKs i).1 (hKs i).2.1
      (le_trans (by norm_num) (harea i))
  obtain ⟨L, φ, hφ, hLc, hLne, hLconv, -, hlim⟩ :=
    exists_tendsto_hausdorffDist (fun i => (hKs i).1.1.isCompact)
      (fun i => (hKs i).1.1.nonempty) (fun i => (hKs i).1.1.convex) hball
  have hvol : ENNReal.ofReal ((1 : ℝ) / 4) ≤ volume L :=
    le_volume_of_tendsto_hausdorffDist (fun i => (hKs (φ i)).1.1.isCompact)
      (fun i => (hKs (φ i)).1.1.nonempty) hLc hLne hlim
      (Eventually.of_forall (fun i =>
        ofReal_le_volume_of_polyAreaθ (hP (φ i)) (hKs (φ i)).1 (harea (φ i)))).frequently
  have hLvol : volume L ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, ENNReal.ofReal_eq_zero] at hvol
    norm_num at hvol
  refine ⟨L, isCap_of_tendstoθ (fun i => (hKs (φ i)).1.1) hLc hLne hLconv hLvol hlim,
    fun i => 2 ^ (φ i + 1), fun i => Ks (φ i), ?_, fun i => ⟨hn1 (φ i), φ i + 1, rfl⟩,
    fun i => hKs (φ i), hlim⟩
  intro i j hij
  exact Nat.pow_lt_pow_right one_lt_two (by have := hφ hij; omega)

/-- **Theorem 6.6.3(b)** (Baek's Theorem 3.5.4): a balanced maximum ω-cap contains its
niche. -/
theorem IsBalancedMaxCapθ.nicheθ_subset (hs : Setup θ ω) (hK : IsBalancedMaxCapθ θ ω K) :
    nicheθ θ ω K ⊆ K := by
  obtain ⟨hcap, n, Ks, hmono, hn, hmax, hlim⟩ := hK
  have hP : ∀ i, PolySetupθ θ ω (uniformAngles ω (n i)) :=
    fun i => ⟨hs, uniformAngles_isAngleSet hs.ω_pos (hn i).1⟩
  have hsub : ∀ i, polyNicheθ θ ω (uniformAngles ω (n i)) (Ks i) ⊆ Ks i := fun i =>
    polyNiche_subset_of_balancedθ (hP i) (hmax i).1
      (fun s hs => IsMaxPolyCapθ.balanced (hP i) (hmax i) hs)
  intro p hp
  have hev := eventually_mem_polyNicheθ hs.ω_pos hcap.isCompact hcap.nonempty
    (fun i => (hmax i).1.1.isCompact) (fun i => (hmax i).1.1.nonempty)
    hmono.tendsto_atTop hlim hp
  have hinf : Metric.infDist p K ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hev] with i hi
    exact Metric.infDist_le_hausdorffDist_of_mem (hsub i hi)
      (hausdorffEDist_ne_top_of_isCompact (hmax i).1.1.isCompact hcap.isCompact
        (hmax i).1.1.nonempty hcap.nonempty)
  exact (hcap.isCompact.isClosed.mem_iff_infDist_zero hcap.nonempty).2
    (le_antisymm hinf Metric.infDist_nonneg)

/-- **Theorem 6.6.3(c)**, convergence: along maximum polygon caps on refining dyadic meshes
converging to an ω-cap `K`, `A_{Θ_{n_i}}(K_i) → A(K)`. -/
theorem tendsto_polyAreaθ (hs : Setup θ ω) (hK : IsCapθ θ ω K) {n : ℕ → ℕ}
    {Ks : ℕ → Set ℝ²} (hmono : StrictMono n) (hn : ∀ i, 1 < n i)
    (hKs : ∀ i, IsMaxPolyCapθ θ ω (uniformAngles ω (n i)) (Ks i))
    (hlim : Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0)) :
    Tendsto (fun i => polyAreaθ θ ω (uniformAngles ω (n i)) (Ks i)) atTop
      (𝓝 (areaθ θ ω K)) := by
  have hP : ∀ i, PolySetupθ θ ω (uniformAngles ω (n i)) :=
    fun i => ⟨hs, uniformAngles_isAngleSet hs.ω_pos (hn i)⟩
  have hlow : ∀ i, areaθ θ ω K ≤ polyAreaθ θ ω (uniformAngles ω (n i)) (Ks i) :=
    fun i => areaθ_le_polyAreaθ_of_max (hP i) hK (hKs i)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (hlow i),
    fun a ha => ?_⟩
  filter_upwards [eventually_polyAreaθ_le hs hK hmono hn (fun i => (hKs i).1) hlim
    (by linarith : (0 : ℝ) < (a - areaθ θ ω K) / 2)] with i hi
  linarith

/-- **Theorem 6.6.3(c)** (Baek's Theorem 3.5.5), maximality: a balanced maximum ω-cap
maximizes `A` over all ω-caps. -/
theorem IsBalancedMaxCapθ.isMax (hs : Setup θ ω) (hK : IsBalancedMaxCapθ θ ω K)
    {K' : Set ℝ²} (hK' : IsCapθ θ ω K') : areaθ θ ω K' ≤ areaθ θ ω K := by
  obtain ⟨hcap, n, Ks, hmono, hn, hmax, hlim⟩ := hK
  have hP : ∀ i, PolySetupθ θ ω (uniformAngles ω (n i)) :=
    fun i => ⟨hs, uniformAngles_isAngleSet hs.ω_pos (hn i).1⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨i, hi⟩ := (eventually_polyAreaθ_le hs hcap hmono (fun i => (hn i).1)
    (fun i => (hmax i).1) hlim hε).exists
  exact (areaθ_le_polyAreaθ_of_max (hP i) hK' (hmax i)).trans hi

theorem thm663a : Thm663a := fun _ _ hs => exists_isBalancedMaxCapθ hs

theorem thm663b : Thm663b := fun _ _ _ hs hK => hK.nicheθ_subset hs

theorem thm663c : Thm663c := fun _ _ _ _ hs hK hK' => hK.isMax hs hK'

theorem thm663cLim : Thm663cLim := fun _ _ _ _ _ hs hK hmono hn hKs hlim =>
  tendsto_polyAreaθ hs hK hmono (fun i => (hn i).1) hKs hlim

end Thm663

/-! ## Mirror symmetry of balanced maximum caps (Theorem 6.6.3(a)) -/

section Mirror

theorem uniformAngles_symmθ {n : ℕ} {t : ℝ} (ht : t ∈ uniformAngles ω n) :
    ω - t ∈ uniformAngles ω n := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨hi0, hin⟩ := Finset.mem_Ioo.1 hi
  have hn' : (0 : ℝ) < n := by exact_mod_cast lt_trans hi0 hin
  refine Finset.mem_image.2 ⟨n - i, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.cast_sub hin.le]
  field_simp

theorem mirrorθ_mem_Pθ_iff {p : ℝ²} : mirrorθ θ ω p ∈ Pθ θ ω ↔ p ∈ Pθ θ ω := by
  rw [Pθ_eq_para, mirrorθ, mem_para_mirror]

theorem mirrorθ_mem_QplusSθ_iff (S : Set ℝ²) (t : ℝ) {p : ℝ²} :
    mirrorθ θ ω p ∈ QplusSθ θ S (ω - t) ↔ p ∈ QplusSθ θ (mirrorθ θ ω '' S) t := by
  simp only [QplusSθ, hpLe, mem_inter_iff, mem_ofPred_eq, inner_mirrorθ_u',
    supportFn_mirrorθ]
  have e1 : al θ ω + π / 2 - al θ (ω - t) = be t := by simp only [al, be]; ring
  have e2 : al θ ω + π / 2 - be (ω - t) = al θ t := by simp only [al, be]; ring
  rw [e1, e2, show al θ ω + π / 2 - al θ t = be (ω - t) by simp only [al, be]; ring,
    show al θ ω + π / 2 - be t = al θ (ω - t) by simp only [al, be]; ring]
  exact and_comm

theorem polyCapθ_mirrorθ (hsym : ∀ t ∈ Θ, ω - t ∈ Θ) (K : Set ℝ²) :
    polyCapθ θ ω Θ (mirrorθ θ ω '' K) = mirrorθ θ ω '' polyCapθ θ ω Θ K := by
  ext p
  rw [mem_mirrorθ_image]
  simp only [polyCapθ, mem_inter_iff, mem_iInter₂, mirrorθ_mem_Pθ_iff]
  refine and_congr_right fun _ => ⟨fun h t ht => ?_, fun h t ht => ?_⟩
  · have := h (ω - t) (hsym t ht)
    rwa [← mirrorθ_mem_QplusSθ_iff, sub_sub_cancel] at this
  · rw [← mirrorθ_mem_QplusSθ_iff]
    exact h (ω - t) (hsym t ht)

theorem polyNicheθ_mirrorθ (hsym : ∀ t ∈ Θ, ω - t ∈ Θ) (K : Set ℝ²) :
    polyNicheθ θ ω Θ (mirrorθ θ ω '' K) = mirrorθ θ ω '' polyNicheθ θ ω Θ K := by
  ext p
  rw [mem_mirrorθ_image]
  simp only [polyNicheθ, mem_inter_iff, mem_iUnion₂, exists_prop, mirrorθ_mem_fanθ_iff]
  refine and_congr_right fun _ => ⟨fun ⟨t, ht, hpt⟩ => ⟨ω - t, hsym t ht,
    (mirrorθ_mem_wedgeS_iff K t).2 hpt⟩, fun ⟨s, hs, hps⟩ => ?_⟩
  refine ⟨ω - s, hsym s hs, ?_⟩
  rw [← mirrorθ_mem_wedgeS_iff K (ω - s), sub_sub_cancel]
  exact hps

theorem polyAreaθ_mirrorθ (hsym : ∀ t ∈ Θ, ω - t ∈ Θ) (K : Set ℝ²) :
    polyAreaθ θ ω Θ (mirrorθ θ ω '' K) = polyAreaθ θ ω Θ K := by
  rw [polyAreaθ, polyAreaθ, polyCapθ_mirrorθ hsym, polyNicheθ_mirrorθ hsym, mirrorθ,
    volume_mirror_image, volume_mirror_image]

theorem IsPolyCapθ.image_mirrorθ (hP : PolySetupθ θ ω Θ) (hsym : ∀ t ∈ Θ, ω - t ∈ Θ)
    (hK : IsPolyCapθ θ ω Θ K) : IsPolyCapθ θ ω Θ (mirrorθ θ ω '' K) := by
  have h := isPolyCap_polyCapθ hP hK.1.image_mirrorθ
  rwa [polyCapθ_mirrorθ hsym, IsPolyCapθ.polyCapθ_eq hP hK] at h

/-- The corner `C = (tan(ε/2), 1)` lies on the mirror axis. -/
theorem mirrorθ_topC (hs : Setup θ ω) : mirrorθ θ ω (topC θ ω) = topC θ ω := by
  have hε0 : 0 ≤ θ - ω := by linarith [hs.ω_le]
  have hε1 : θ - ω < π / 2 := by linarith [hs.θ_le, hs.ω_pos]
  have hc : 0 < cos ((θ - ω) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have e : al θ ω + π / 2 = π - 2 * ((θ - ω) / 2) := by simp only [al]; ring
  have hsn : sin (al θ ω + π / 2) = 2 * sin ((θ - ω) / 2) * cos ((θ - ω) / 2) := by
    rw [e, sin_pi_sub, sin_two_mul]
  have hcs : cos (al θ ω + π / 2) = -(2 * cos ((θ - ω) / 2) ^ 2 - 1) := by
    rw [e, cos_pi_sub, cos_two_mul]
  have hsq := sin_sq_add_cos_sq ((θ - ω) / 2)
  refine ext_two ?_ ?_
  · rw [mirrorθ, mirror_coord_zero, hsn, hcs]
    simp only [topC, tan_eq_sin_div_cos]
    simp
    field_simp
    ring
  · rw [mirrorθ, mirror_coord_one, hsn, hcs]
    simp only [topC, tan_eq_sin_div_cos]
    simp
    field_simp
    linear_combination 2 * hsq

theorem IsMaxPolyCapθ.image_mirrorθ (hs : Setup θ ω) (hP : PolySetupθ θ ω Θ)
    (hsym : ∀ t ∈ Θ, ω - t ∈ Θ) (hK : IsMaxPolyCapθ θ ω Θ K) :
    IsMaxPolyCapθ θ ω Θ (mirrorθ θ ω '' K) := by
  refine ⟨hK.1.image_mirrorθ hP hsym, ?_, fun K' hK' => ?_⟩
  · rw [mem_mirrorθ_image, mirrorθ_topC hs]; exact hK.2.1
  · rw [polyAreaθ_mirrorθ hsym, ← polyAreaθ_mirrorθ hsym K']
    exact hK.2.2 _ (hK'.image_mirrorθ hP hsym)

/-- **Theorem 6.6.3(a)**, symmetry: the mirror image of a balanced maximum ω-cap is one. -/
theorem IsBalancedMaxCapθ.image_mirrorθ (hs : Setup θ ω) (hK : IsBalancedMaxCapθ θ ω K) :
    IsBalancedMaxCapθ θ ω (mirrorθ θ ω '' K) := by
  obtain ⟨hcap, n, Ks, hmono, hn, hmax, hlim⟩ := hK
  refine ⟨hcap.image_mirrorθ, n, fun i => mirrorθ θ ω '' Ks i, hmono, hn, fun i => ?_, ?_⟩
  · exact (hmax i).image_mirrorθ hs ⟨hs, uniformAngles_isAngleSet hs.ω_pos (hn i).1⟩
      (fun t ht => uniformAngles_symmθ ht)
  · have hiso : Isometry (mirrorθ θ ω) := by
      rw [mirrorθ, ← coe_mirrorL]; exact (mirrorL _).isometry
    simpa only [Metric.hausdorffDist_image hiso] using hlim

theorem thm663aMirror : Thm663aMirror := fun _ _ _ hs hK => hK.image_mirrorθ hs

end Mirror

end AngledSofa.Acute
