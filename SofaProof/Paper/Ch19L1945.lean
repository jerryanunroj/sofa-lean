import SofaProof.Paper.Ch19L1944
import SofaProof.Paper.Ch19L1945Area

/-!
# Lemma 19.4.5: moving a cut (and one inclusion of Lemma 19.4.3)

* `tailB'_sub_tailB` (**Lemma 19.4.3**, the inclusion into the tail region): if `B_K` meets
  `Π_α` and the floor at the cut `a`, then every `z ∈ K` with `z₂ > 0`, `A_z(a) > 0` and
  `A_z(t) < 0` for some `t ∈ (a, θ)` lies in `R_B = conv({X_α(a)} ∪ B_K) ∖ B_K`. The reverse
  inclusion (up to the null set of boundary points) is `tailB_sub` of `S1948Point.lean`. The
  proof is the cone argument of Lemma 19.2.2: `K ∩ (B_K + C) = B_K` for the cone `C` spanned
  by `v_α(a)` and `e₁` (`mem_Bcut_of_cone`).
* `lemma_19_4_5` (**Lemma 19.4.5**): with `Γ_B = C_α[φ, φ']`, for almost every `z` above the
  floor, `wind(Γ_B, z) + 1_{R_B}(z) ≤ 1_{R_{B'} ∩ N(K)}(z) + n_B(z)`, and
  `∫ n_B = ½ ∫_φ^θ (sF⁻)² dt` (`lintegral_passB`, from the area formula with multiplicity of
  `Ch19L1945Area.lean`). `lemma_19_4_5_adapt` specializes `φ'` to the adapted cut `adaptL`.

The statements assume `π/2 < θ < π` and a regular cap, as in Chapter 19. Only the `α`-halves of
admissibility (Definition 19.4.1) at `φ` and `φ'` are used, together with `F < 0` on `[φ, φ')`
(which holds at the adapted cut). The mirror estimate at `χ` (stated in the paper as a remark
after the proof) is `lemma_19_4_5_D` in `Ch19L1945D.lean`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa Filter Topology Classical MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Wind
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Lemma 19.4.3: the tail region in wall coordinates -/

theorem inner_u_al_coord (θ t : ℝ) (c : ℝ²) :
    ⟪c, u (al θ t)⟫ = c 0 * sin (θ - t) + c 1 * cos (θ - t) := by
  simp [inner_eq, u]

/-- The cone `C` spanned by `v_α(a)` and `e₁` (the closed cone `⟪c, u_α(a)⟫ ≥ 0`, `c₂ ≥ 0`)
has nonnegative scalar product with `u_α(t)` for `a ≤ t ≤ θ` (proof of Lemma 19.2.2). -/
theorem cone_inner_nonneg {a t : ℝ} (hθπ : θ < π) (ha : 0 < a) (haθ : a < θ) (hat : a ≤ t)
    (htθ : t ≤ θ)
    {c : ℝ²} (h1 : 0 ≤ ⟪c, u (al θ a)⟫) (h2 : 0 ≤ c 1) : 0 ≤ ⟪c, u (al θ t)⟫ := by
  rw [inner_u_al_coord] at h1 ⊢
  have hd : 0 < sin (θ - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hσ : 0 ≤ sin (θ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hδσ : 0 ≤ sin (t - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e : sin (θ - a) * (c 0 * sin (θ - t) + c 1 * cos (θ - t)) =
      sin (θ - t) * (c 0 * sin (θ - a) + c 1 * cos (θ - a)) + c 1 * sin (t - a) := by
    have e2 : sin (t - a) = sin (θ - a) * cos (θ - t) - cos (θ - a) * sin (θ - t) := by
      rw [← sin_sub]; ring_nf
    rw [e2]; ring
  have : 0 ≤ sin (θ - a) * (c 0 * sin (θ - t) + c 1 * cos (θ - t)) := by
    rw [e]; exact add_nonneg (mul_nonneg hσ h1) (mul_nonneg h2 hδσ)
  by_contra hc; push Not at hc; nlinarith

/-- `B_K + C ⊂ H^α(t)` for `a ≤ t ≤ θ`: a point of `K` in `B_K + C` lies in `B_K`. -/
theorem mem_Bcut_of_cone (hθ1 : π / 2 < θ) (hθπ : θ < π) {a : ℝ} (ha : 0 < a) (haθ : a < θ)
    {w p : ℝ²}
    (hw : w ∈ Bcut θ a K) (hp : p ∈ K) (h1 : wallAz θ K w a ≤ wallAz θ K p a)
    (h2 : w 1 ≤ p 1) : p ∈ Bcut θ a K := by
  refine ⟨hp, mem_iInter₂.2 fun t ht => ?_⟩
  have hwt := (mem_hpB_iff hθ1 hθπ w t).1 (mem_iInter₂.1 hw.2 t ht)
  rw [mem_hpB_iff hθ1 hθπ]
  have hc := cone_inner_nonneg (c := p - w) hθπ ha haθ ht.1 ht.2
    (by rw [inner_sub_left]; unfold wallAz at h1; rw [inner_sub_left, inner_sub_left] at h1
        linarith)
    (by simp only [PiLp.sub_apply]; linarith)
  unfold wallAz at hwt ⊢
  rw [inner_sub_left] at hc
  rw [inner_sub_left] at hwt ⊢
  linarith

/-- The wall coordinates `(A_p(a), p₂)` determine `p`. -/
theorem eq_of_wall_coords {a : ℝ} (hs : sin (θ - a) ≠ 0) {p p' : ℝ²}
    (h1 : wallAz θ K p a = wallAz θ K p' a) (h2 : p 1 = p' 1) : p = p' := by
  unfold wallAz at h1
  simp only [inner_sub_left, inner_u_al_coord, h2] at h1
  have h0 : p 0 = p' 0 := by
    have : (p 0 - p' 0) * sin (θ - a) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hs
  ext i; fin_cases i
  · exact h0
  · exact h2

theorem convex_Bcut (hK : IsCapI θ K) (a : ℝ) :
    Convex ℝ (Bcut θ a K) :=
  hK.convex.inter (convex_iInter₂ fun _ _ => convex_ge_inner _ _)

/-- **Lemma 19.4.3, the inclusion into the tail region.** If `B_K` meets `Π_α` and the floor at
the cut `a`, every point of `K` above the floor with `A_z(a) > 0` and `A_z(t) < 0` for some
`t ∈ (a, θ)` lies in `R_B = conv({X_α(a)} ∪ B_K) ∖ B_K`. -/
theorem tailB'_sub_tailB (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) {a : ℝ}
    (ha : 0 < a) (haθ : a < θ) (hadm : AdmAl θ a K) : tailB' θ K a ⊆ tailB θ a K := by
  rintro z ⟨hzK, hz1, hAz, t, ht, hAt⟩
  have hs : 0 < sin (θ - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hnB : z ∉ Bcut θ a K := fun h => by
    have := (mem_hpB_iff hθ1 hθπ z t).1 (mem_iInter₂.1 h.2 t ⟨ht.1.le, ht.2.le⟩)
    linarith
  refine ⟨?_, hnB⟩
  obtain ⟨Y, hY, hYA⟩ := hadm.wall
  obtain ⟨Y0, hY0, hY01⟩ := hadm.floor
  set X := footAl θ K a
  have hXA : wallAz θ K X a = 0 := wallAz_footAl θ K a
  have hX1 : X 1 = 0 := footAl_one hs.ne'
  have hy : 0 ≤ Y 1 := by
    have := (mem_hpB_iff hθ1 hθπ Y θ).1 (mem_iInter₂.1 hY.2 θ ⟨haθ.le, le_rfl⟩)
    rwa [wallAz_top hK hθ1 hθπ] at this
  have hx : 0 ≤ wallAz θ K Y0 a := (mem_hpB_iff hθ1 hθπ Y0 a).1
    (mem_iInter₂.1 hY0.2 a ⟨le_rfl, haθ.le⟩)
  set A := wallAz θ K z a
  set h := z 1
  -- the degenerate case: `X ∈ B_K`
  have hdeg : X ∉ Bcut θ a K := fun hXB => hnB (mem_Bcut_of_cone hθ1 hθπ ha haθ hXB hzK
    (by rw [hXA]; exact hAz.le) (by rw [hX1]; exact hz1.le))
  have hypos : 0 < Y 1 := by
    rcases hy.lt_or_eq with h' | h'
    · exact h'
    · have hYX : Y = X := eq_of_wall_coords hs.ne' (by rw [hYA, hXA]) (by rw [← h', hX1])
      exact absurd (hYX ▸ hY) hdeg
  have hxpos : 0 < wallAz θ K Y0 a := by
    rcases hx.lt_or_eq with h' | h'
    · exact h'
    · have hYX : Y0 = X := eq_of_wall_coords hs.ne' (by rw [← h', hXA]) (by rw [hY01, hX1])
      exact absurd (hYX ▸ hY0) hdeg
  set x := wallAz θ K Y0 a
  set y := Y 1
  set l := 1 / (A / x + h / y)
  have hl : 0 < l := by positivity
  have hsum : l * A / x + l * h / y = 1 := by
    simp only [l]; field_simp
  set s := l * A / x
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by have : 0 ≤ l * h / y := by positivity
                         linarith
  set P := Y + s • (Y0 - Y)
  have hP : P ∈ Bcut θ a K := (convex_Bcut hK a).add_smul_sub_mem hY hY0 ⟨hs0, hs1⟩
  have hPA : wallAz θ K P a = l * A := by
    simp only [P]; rw [wallAz_lineMap, hYA]; simp only [s]; field_simp; ring
  have hP1 : P 1 = l * h := by
    simp only [P, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hY01]
    have : 1 - s = l * h / y := by linarith
    calc y + s * (0 - y) = y * (1 - s) := by ring
      _ = l * h := by rw [this]; field_simp
  have hPeq : P = X + l • (z - X) := by
    refine eq_of_wall_coords (K := K) hs.ne' ?_ ?_
    · rw [hPA, show X + l • (z - X) = X + l • (z - X) from rfl, wallAz_lineMap, hXA]; ring
    · rw [hP1]; simp [hX1, h]
  rcases le_or_gt 1 l with hl1 | hl1
  · -- `z` lies on the segment from `X_α(a)` to `P`
    refine segment_subset_convexHull (mem_insert _ _) (mem_insert_of_mem _ hP) ?_
    refine ⟨1 - 1 / l, 1 / l, by
      have : 1 / l ≤ 1 := by rw [div_le_one hl]; exact hl1
      linarith, by positivity, by ring, ?_⟩
    rw [hPeq]
    have hl0 : l ≠ 0 := hl.ne'
    rw [smul_add, smul_smul, one_div, inv_mul_cancel₀ hl0, one_smul]
    module
  · -- otherwise `z ∈ P + C ⊂ B_K`
    exfalso
    apply hnB
    refine mem_Bcut_of_cone hθ1 hθπ ha haθ hP hzK ?_ ?_
    · rw [hPA]; nlinarith
    · rw [hP1]; nlinarith


/-! ## The passages `n_B` and their integral -/

/-- The passages counted by `n_B(z)` in Lemma 19.4.5: times `φ < t < θ` with
`z = Φ(t, μ) = q(t) + μ v_α(t)` for some `0 < μ < −sF(t)`. -/
def passB (θ : ℝ) (K : Set ℝ²) (φ : ℝ) (z : ℝ²) : Set ℝ :=
  {t ∈ Ioo φ θ | ∃ μ : ℝ, 0 < μ ∧ μ < -(sin θ * armF θ K t) ∧
    z = innerC θ K t + μ • v (al θ t)}

theorem continuous_fanA (hK : IsCapI θ K) : Continuous (fanA θ K) := by
  have hv : Continuous fun t => v (al θ t) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_v_al θ t).continuousAt
  have h0 : Continuous fun p : ℝ² => p 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun p : ℝ² => p 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  unfold fanA
  exact ((continuous_innerC_of hK).comp h0).add (h1.smul (hv.comp h0))


/-- The parameter region `{φ < t < θ, 0 < μ < −sF(t)}` of the passages. -/
def slabB (θ : ℝ) (K : Set ℝ²) (φ : ℝ) : Set ℝ² :=
  slab (Ioo φ θ) (fun _ => 0) (fun t => -(sin θ * armFc θ K t))

theorem encard_passB {φ : ℝ} (hφ : 0 < φ) (z : ℝ²) :
    (passB θ K φ z).encard = {p ∈ slabB θ K φ | fanA θ K p = z}.encard := by
  have hinj : InjOn (fun p : ℝ² => p 0) {p ∈ slabB θ K φ | fanA θ K p = z} := by
    rintro p ⟨-, hp⟩ p' ⟨-, hp'⟩ h0
    simp only at h0
    unfold fanA at hp hp'
    rw [h0] at hp
    have h1 : p 1 = p' 1 := by
      have e1 := inner_add_v_al_sub θ K (p' 0) (p 1)
      have e2 := inner_add_v_al_sub θ K (p' 0) (p' 1)
      rw [hp] at e1; rw [hp'] at e2
      rw [← e1, ← e2]
    ext i; fin_cases i
    · exact h0
    · exact h1
  rw [← hinj.encard_image]
  congr 1
  ext t; constructor
  · rintro ⟨ht, μ, hμ0, hμ1, rfl⟩
    refine ⟨!₂[t, μ], ⟨⟨ht, hμ0, ?_⟩, by simp [fanA]⟩, rfl⟩
    show μ < -(sin θ * armFc θ K t)
    rw [armFc_eq ⟨hφ.le.trans ht.1.le, ht.2.le⟩]; exact hμ1
  · rintro ⟨p, ⟨⟨ht, hμ0, hμ1⟩, hp⟩, rfl⟩
    refine ⟨ht, p 1, hμ0, ?_, hp.symm⟩
    rw [← armFc_eq ⟨hφ.le.trans ht.1.le, ht.2.le⟩]; exact hμ1

/-- **The integral of `n_B`** (Lemma 19.4.5): `∫ n_B = ½ ∫_φ^θ (sF⁻)² dt`. -/
theorem lintegral_passB (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {φ : ℝ}
    (hφ : 0 < φ) (hφθ : φ < θ) :
    ∫⁻ z, (((passB θ K φ z).encard : ℕ∞) : ℝ≥0∞) =
      ENNReal.ofReal (1 / 2 * ∫ t in φ..θ, (sin θ * max (-armF θ K t) 0) ^ 2) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hFc := continuous_armFc hθ1 hθπ hK
  have hhi : Measurable fun t => -(sin θ * armFc θ K t) :=
    (measurable_const.mul hFc.measurable).neg
  have hSm : MeasurableSet (slabB θ K φ) := measurableSet_slab measurableSet_Ioo measurable_const hhi
  have hSI : ∀ p ∈ slabB θ K φ, p 0 ∈ Ioo 0 θ := fun p hp => ⟨hφ.trans hp.1.1, hp.1.2⟩
  have hdet : ∀ p ∈ slabB θ K φ, (dFanA θ K p).det = -(sin θ * armFc θ K (p 0) + p 1) := by
    intro p hp
    rw [det_fanA, armFc_eq ⟨(hSI p hp).1.le, (hSI p hp).2.le⟩]
  simp_rw [encard_passB hφ]
  rw [lintegral_encard_fiber (continuous_fanA hK.isCap) hSm
    (fun p hp => (hasFDerivAt_fanA hθ1 hθπ hK (hSI p hp)).hasFDerivWithinAt)
    (fun p hp => by rw [hdet p hp]; have := hp.2.2; linarith)]
  rw [setLIntegral_congr_fun hSm (fun p hp => by rw [hdet p hp])]
  have hJ : Measurable fun p : ℝ² => -(sin θ * armFc θ K (p 0) + p 1) :=
    ((measurable_const.mul (hFc.measurable.comp measurable_p0)).add measurable_p1).neg
  rw [slabB, setLIntegral_slab measurableSet_Ioo measurable_const hhi hJ.abs.ennreal_ofReal]
  rw [← intervalIntegral.integral_const_mul]
  refine lint_Ioo_eq hφθ.le ?_ (fun x _ => by positivity) ?_
  · have hF := (continuousOn_armF_reg hθ1 hθπ hK).mono
      (show Icc φ θ ⊆ Icc 0 θ from fun t ht => ⟨by linarith [ht.1], ht.2⟩)
    exact continuousOn_const.mul ((continuousOn_const.mul
      (ContinuousOn.sup hF.neg continuousOn_const)).pow 2)
  · intro x hx
    have hFx : armFc θ K x = armF θ K x := armFc_eq ⟨by linarith [hx.1], hx.2.le⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hFx, abs_neg]
    rcases le_or_gt 0 (armF θ K x) with hF | hF
    · have he : Ioo (0 : ℝ) (-(sin θ * armF θ K x)) = ∅ :=
        Ioo_eq_empty (by nlinarith)
      rw [he, Measure.restrict_empty, lintegral_zero_measure, max_eq_right (by linarith)]
      simp
    · rw [lintegral_abs_add_neg (by nlinarith) (by linarith), max_eq_left (by linarith)]
      congr 1; ring


/-! ## Lemma 19.4.5 -/

theorem generic_Ioo_of_notMem_excA {r u : ℝ} {z : ℝ²} (hz : z ∉ excA θ K r u) :
    ∀ t ∈ Ioo 0 θ, innerC θ K t ≠ z ∧ (wallAz θ K z t = 0 → dA θ K z t ≠ 0) := by
  simp only [excA, mem_union, mem_ofPred_eq, not_or] at hz
  obtain ⟨⟨-, h3⟩, h4⟩ := hz
  intro t ht
  refine ⟨fun he => h3 ⟨!₂[t, 0], ⟨ht, by simp⟩, ?_⟩, fun hA hd => h4 ⟨!₂[t, ⟪z - innerC θ K t,
    v (al θ t)⟫], ⟨ht, ?_⟩, ?_⟩⟩
  · simp [fanA, he]
  · show ⟪z - innerC θ K t, v (al θ t)⟫ = -(sin θ * armFc θ K t)
    rw [armFc_eq ⟨ht.1.le, ht.2.le⟩]
    unfold dA at hd; linarith
  · show innerC θ K t + ⟪z - innerC θ K t, v (al θ t)⟫ • v (al θ t) = z
    exact (eq_add_v_al_of_wallAz hA).symm

/-- **Lemma 19.4.5 (moving a cut), pointwise form.** Let `π/2 < θ < π`, `K` a regular cap,
`0 < φ ≤ φ' < θ`, with `K` admissible (the `α`-half of Definition 19.4.1) at `φ` and at `φ'`,
and `F < 0` on `[φ, φ')`. Then for every `z` above the floor outside the null set `excA`, the
passages `n_B(z)` are finite and
`wind(C_α[φ, φ'], z) + 1_{R_B}(z) ≤ 1_{R_{B'} ∩ N(K)}(z) + n_B(z)`. -/
theorem moveCut_of_generic (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {φ φ' : ℝ} (hφ : 0 < φ) (hφφ' : φ ≤ φ') (hφ'θ : φ' < θ) (hadm : AdmAl θ φ K)
    (hadm' : AdmAl θ φ' K) (hF : ∀ t ∈ Ico φ φ', armF θ K t < 0) {z : ℝ²} (hz1 : 0 < z 1)
    (hz : z ∉ excA θ K φ φ') :
    (passB θ K φ z).Finite ∧
      wind (cycA θ K φ φ') z + (tailB θ φ K).indicator 1 z ≤
        (tailB θ φ' K ∩ nicheI θ K).indicator 1 z + (passB θ K φ z).ncard := by
  have hC := hK.isCap
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  obtain ⟨h1, h2, h3, h4⟩ := generic_of_notMem_excA hφ hφ'θ hz
  have hgen := generic_Ioo_of_notMem_excA hz
  obtain ⟨-, hN, hw⟩ := wind_cycA_of_generic hθ1 hθπ hK hφ hφφ' hφ'θ hz1 h1 h2 h3 h4
  have hEe : exitsA θ K z φ φ' = ∅ := by
    rw [exitsA_eq hθ1 hθπ hK hφ hφ'θ h1 h2 h4]
    refine eq_empty_of_forall_notMem fun t ⟨hc, hpos⟩ => ?_
    have ht := mem_Ioo_of_cross hθ1 hθπ hK hφ hφ'θ h1 h2 h4 hc
    have hFt := hF t ⟨ht.1.le, ht.2⟩
    have hμ : ⟪z - innerC θ K t, v (al θ t)⟫ < 0 := hc.2.2
    unfold dA at hpos; nlinarith
  rw [hEe, ncard_empty, Nat.cast_zero, zero_sub] at hw
  have hcont : Continuous (wallAz θ K z) := continuous_wallAz hθ1 hθπ hC.isCompact hC.nonempty z
  have htop : wallAz θ K z θ = z 1 := wallAz_top hC hθ1 hθπ z
  -- finiteness of the passages
  have hfin : (passB θ K φ z).Finite := by
    have hzs : (zeroSet (fun s => wallAz θ K z s) φ θ).Finite := by
      refine zeroSet_finite hcont.continuousOn fun t ht => ?_
      have htI : t ∈ Ioo φ θ := ⟨lt_of_le_of_ne ht.1.1 (fun h => h1 (h ▸ ht.2)),
        lt_of_le_of_ne ht.1.2 (fun h => by
          have h0 : wallAz θ K z t = 0 := ht.2
          rw [h, htop] at h0; linarith)⟩
      have ht0 : t ∈ Ioo 0 θ := ⟨hφ.trans htI.1, htI.2⟩
      exact ⟨dA θ K z t, hasDerivAt_wallAz_reg hθ1 hθπ hK z ht0, (hgen t ht0).2 ht.2⟩
    refine hzs.subset fun t htp => ?_
    obtain ⟨ht, μ, -, -, he⟩ := htp
    refine ⟨Ioo_subset_Icc_self ht, ?_⟩
    show wallAz θ K z t = 0
    rw [he]; exact wallAz_add_v_al θ K t μ
  refine ⟨hfin, ?_⟩
  have hI2 : (0 : ℝ) ≤ (tailB θ φ' K ∩ nicheI θ K).indicator 1 z :=
    indicator_nonneg (fun _ _ => zero_le_one) z
  have hnB : (0 : ℝ) ≤ (passB θ K φ z).ncard := Nat.cast_nonneg _
  have hNn : (0 : ℝ) ≤ (entriesA θ K z φ φ').ncard := Nat.cast_nonneg _
  by_cases hzB : z ∉ tailB θ φ K
  · rw [indicator_of_notMem hzB, hw]; linarith
  push Not at hzB
  rw [indicator_of_mem hzB, Pi.one_apply, hw]
  rcases (entriesA θ K z φ φ').eq_empty_or_nonempty with hNe | hNe
  swap
  · have : (1 : ℝ) ≤ (entriesA θ K z φ φ').ncard := by
      exact_mod_cast (ncard_pos hN).2 hNe
    linarith
  rw [hNe, ncard_empty, Nat.cast_zero, neg_zero, zero_add]
  -- follow the first zero of `A_z` after `φ`
  obtain ⟨hzK, -, hAφ, t0, ht0, hAt0⟩ :=
    tailB_sub hθ1 hθπ hC hφ (hφφ'.trans_lt hφ'θ) hadm hzB
  have hAφ' : 0 < wallAz θ K z φ := lt_of_le_of_ne hAφ (Ne.symm h1)
  obtain ⟨τ, hτ, hAτ, hpos⟩ := exists_first_zero ht0.1.le hcont.continuousOn hAφ' hAt0.le
  have hτI : τ ∈ Ioo 0 θ := ⟨by linarith [hτ.1], by linarith [hτ.2, ht0.2]⟩
  have hzeq := eq_add_v_al_of_wallAz hAτ
  set μ := ⟪z - innerC θ K τ, v (al θ τ)⟫ with hμ
  have hD := hasDerivAt_wallAz_reg hθ1 hθπ hK z hτI
  have hDle : dA θ K z τ ≤ 0 := by
    by_contra hc; push Not at hc
    obtain ⟨s, hs1, hsI⟩ := ((ev_left_lt' hD hc).and (Ioo_mem_nhdsLT hτ.1)).exists
    rw [hAτ] at hs1
    have := hpos s ⟨hsI.1.le, hsI.2⟩
    linarith
  have hDlt : dA θ K z τ < 0 := lt_of_le_of_ne hDle ((hgen τ hτI).2 hAτ)
  have hμ0 : μ ≠ 0 := by
    intro h0; apply (hgen τ hτI).1
    rw [hzeq, h0, zero_smul, add_zero]
  rcases lt_or_gt_of_ne hμ0 with hμn | hμp
  · -- an entry into the wedge; it happens after the new cut
    have hφ'τ : φ' < τ := by
      by_contra hc; push Not at hc
      rcases hc.lt_or_eq with hlt | heq
      · have hmem : τ ∈ entriesA θ K z φ φ' := by
          rw [entriesA_eq hθ1 hθπ hK hφ hφ'θ h1 h2 h4]
          exact ⟨⟨⟨hτ.1.le, hlt.le⟩, hAτ, hμn⟩, hDlt⟩
        rw [hNe] at hmem; exact hmem
      · exact h2 (heq ▸ hAτ)
    have hAa : 0 < wallAz θ K z φ' := hpos φ' ⟨hφφ', hφ'τ⟩
    have hBτ : wallBz θ K z τ < 0 := by
      rw [wallBz_of_wallAz_zero hAτ]; exact mul_neg_of_pos_of_neg hs hμn
    have hev := wedge_right_of_crossA hθ1 hθπ hK hτI hAτ hBτ hDlt
    obtain ⟨s, hsW, hsI⟩ := (hev.and (Ioo_mem_nhdsGT hτI.2)).exists
    have hAs : wallAz θ K z s < 0 := ((mem_wedgeS_iff hθ1 hθπ K z s).1 hsW).1
    have hmem : z ∈ tailB θ φ' K ∩ nicheI θ K :=
      ⟨tailB'_sub_tailB hθ1 hθπ hC (hφ.trans_le hφφ') hφ'θ hadm'
        ⟨hzK, hz1, hAa, s, ⟨hφ'τ.trans hsI.1, hsI.2⟩, hAs⟩,
        mem_niche_of_wedge ⟨by linarith [hτI.1, hsI.1], hsI.2.le⟩ hsW⟩
    rw [indicator_of_mem hmem, Pi.one_apply]; linarith
  · -- a passage above the corner
    have hmem : τ ∈ passB θ K φ z :=
      ⟨⟨hτ.1, hτI.2⟩, μ, hμp, by unfold dA at hDlt; linarith, hzeq⟩
    have : (1 : ℝ) ≤ (passB θ K φ z).ncard := by
      exact_mod_cast (ncard_pos hfin).2 ⟨τ, hmem⟩
    linarith


/-- **Lemma 19.4.5 (moving a cut).** Let `π/2 < θ < π`, `K` a regular cap, `0 < φ ≤ φ' < θ`,
`K` admissible (the `α`-half of Definition 19.4.1) at `φ` and at `φ'`, and `F < 0` on
`[φ, φ')`. Put `Γ_B = C_α[φ, φ']`. For almost every `z` above the floor, `n_B(z)` is finite and
`wind(Γ_B, z) + 1_{R_B}(z) ≤ 1_{R_{B'} ∩ N(K)}(z) + n_B(z)`; moreover
`∫ n_B = ½ ∫_φ^θ (sF⁻)² dt`, where `n_B` counts passages `z = Φ(t, μ)` with `φ < t < θ` and
`0 < μ < −sF(t)`. -/
theorem lemma_19_4_5 (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {φ φ' : ℝ} (hφ : 0 < φ) (hφφ' : φ ≤ φ') (hφ'θ : φ' < θ) (hadm : AdmAl θ φ K)
    (hadm' : AdmAl θ φ' K) (hF : ∀ t ∈ Ico φ φ', armF θ K t < 0) :
    (∀ᵐ z ∂(volume : Measure ℝ²), 0 < z 1 →
      (passB θ K φ z).Finite ∧
        wind (cycA θ K φ φ') z + (tailB θ φ K).indicator 1 z ≤
          (tailB θ φ' K ∩ nicheI θ K).indicator 1 z + (passB θ K φ z).ncard) ∧
    ∫⁻ z, (((passB θ K φ z).encard : ℕ∞) : ℝ≥0∞) =
      ENNReal.ofReal (1 / 2 * ∫ t in φ..θ, (sin θ * max (-armF θ K t) 0) ^ 2) := by
  refine ⟨?_, lintegral_passB hθ1 hθπ hK hφ (hφφ'.trans_lt hφ'θ)⟩
  filter_upwards [compl_mem_ae_iff.2 (volume_excA hθ1 hθπ hK φ φ')] with z hz hz1
  exact moveCut_of_generic hθ1 hθπ hK hφ hφφ' hφ'θ hadm hadm' hF hz1 hz

/-- Lemma 19.4.5 at the adapted cut `φ' = sup {t ∈ [φ, m] : F < 0 on [φ, t)}` of Section 19.4,
for a split point `m ∈ [φ, θ)`. -/
theorem lemma_19_4_5_adapt (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {φ m : ℝ} (hφ : 0 < φ) (hφm : φ ≤ m) (hmθ : m < θ) (hadm : AdmAl θ φ K)
    (hadm' : AdmAl θ (adaptL θ K φ m) K) :
    (∀ᵐ z ∂(volume : Measure ℝ²), 0 < z 1 →
      (passB θ K φ z).Finite ∧
        wind (cycA θ K φ (adaptL θ K φ m)) z + (tailB θ φ K).indicator 1 z ≤
          (tailB θ (adaptL θ K φ m) K ∩ nicheI θ K).indicator 1 z + (passB θ K φ z).ncard) ∧
    ∫⁻ z, (((passB θ K φ z).encard : ℕ∞) : ℝ≥0∞) =
      ENNReal.ofReal (1 / 2 * ∫ t in φ..θ, (sin θ * max (-armF θ K t) 0) ^ 2) :=
  lemma_19_4_5 hθ1 hθπ hK hφ (adaptL_mem hφm).1 ((adaptL_mem hφm).2.trans_lt hmθ) hadm hadm'
    fun _ hx => armF_neg_of_lt_adaptL hφm hx

end AngledSofa.Obtuse.PatternI
