import SofaProof.FivePhase.Main
import SofaProof.FivePhase.StepThree
import SofaProof.FivePhase.Boundary
import SofaProof.FivePhase.HalfMoment
import SofaProof.FivePhase.Crossing
import SofaProof.FivePhase.EdgeZero
import SofaProof.Acute.PropA43

/-!
# The cubic bound (A.7) of Theorem 10.5.1

This file proves `PhaseCubicBound`: at the solution of Theorem 10.5.1, `sφ ≤ (1 − c)³/12`.

The proof follows "A bound along `T = 0`" in Section A.3:

* **(V1) of Theorem 10.5.1**: every common zero of `N` and `T` in the open triangle has
  `φ + ψ < θ/2` (`Skeleton.zero_sum_lt`). The graph `φ = Φ(ψ)` of `T = 0` starts at the origin
  with `N < 0`, `N > 0` at its first point on `φ + ψ = θ/2` (Section A.3, "The sign at the
  boundary"), so a zero of `N` lies before that point, and it is the only zero.
* **Response to moving the first cut**: for `φ + ψ ≤ θ/2` the derivative of `T(·, ψ)` is at
  most `−s` (`hasDerivAt_Tres_le`). We bound each term of the derivative of the closed form of
  `T` (as in `FivePhase.stepThree`) and use the trigonometric inequality `trig_cut`.
* **The edge `φ = 0`**: `T(0, ψ) = ½ ∫_0^ψ (1 − F₁) sin ≤ ½ ∫_0^ψ (1 − c − t) t ≤ (1 − c)³/12`,
  since `F₁(t) ≥ c + t` (`Tres_zero_le`).

Integrating the derivative bound from `0` to the root gives `sφ ≤ T(0, ψ)`.
-/

noncomputable section

namespace AngledSofa.FivePhase

open Real Set Filter Topology

namespace Skeleton

section Main

variable {H : ℝ} {N T : ℝ → ℝ → ℝ} (hyp : Hyp H N T)
include hyp

/-- **(V1) of Theorem 10.5.1**: the common zero of `N` and `T` satisfies `φ + ψ < H`. -/
theorem zero_sum_lt {φ₀ ψ₀ : ℝ} (hφ0 : 0 < φ₀) (hφψ : φ₀ < ψ₀) (hψH : ψ₀ < H)
    (hN : N φ₀ ψ₀ = 0) (hT : T φ₀ ψ₀ = 0) : φ₀ + ψ₀ < H := by
  have hH := hyp.pos
  obtain ⟨a, ha0, haH, hneg⟩ := exists_neg hyp
  obtain ⟨ψb, hψb0, hψbH, hsumb⟩ := exists_boundary hyp
  set g : ℝ → ℝ := fun ψ => Φ T ψ + ψ with hg_def
  have hg : ContinuousOn g (Ioo 0 H) := (continuousOn_Φ hyp).add continuousOn_id
  have hΦlt : ∀ ψ, 0 < ψ → ψ < H → Φ T ψ < ψ := fun ψ h0 h1 => (Φ_spec hyp h0 h1).1.2
  have hbH : H / 2 ≤ ψb := by
    have := hΦlt ψb hψb0 hψbH; linarith
  set K : Set ℝ := Icc (H / 2) ψb ∩ g ⁻¹' Ici H with hK_def
  have hsub : Icc (H / 2) ψb ⊆ Ioo 0 H := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hKc : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      ((hg.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  have hbK : ψb ∈ K := ⟨⟨hbH, le_rfl⟩, show H ≤ g ψb by simp only [hg_def]; linarith⟩
  have hKne : K.Nonempty := ⟨ψb, hbK⟩
  set ψ₁ := sInf K with hψ₁
  have h1K : ψ₁ ∈ K := hKc.sInf_mem hKne
  have hbdd : BddBelow K := hKc.bddBelow
  have h1lo : H / 2 ≤ ψ₁ := h1K.1.1
  have h1hi : ψ₁ ≤ ψb := h1K.1.2
  have h1H : ψ₁ < H := lt_of_le_of_lt h1hi hψbH
  have h10 : 0 < ψ₁ := by linarith
  -- below `ψ₁` the graph stays below the line `φ + ψ = H`
  have hbelow : ∀ ψ, 0 < ψ → ψ < ψ₁ → g ψ < H := by
    intro ψ h0 h1
    by_contra hn
    push Not at hn
    rcases lt_or_ge ψ (H / 2) with hlt | hge
    · have := hΦlt ψ h0 (by linarith)
      simp only [hg_def] at hn
      linarith
    · have hmem : ψ ∈ K := ⟨⟨hge, by linarith⟩, hn⟩
      have := csInf_le hbdd hmem
      linarith
  have hgt : H / 2 < ψ₁ := by
    rcases h1lo.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := h1K.2
      rw [← h] at h2
      have := hΦlt (H / 2) (by linarith) (by linarith)
      simp only [mem_preimage, mem_Ici, hg_def] at h2
      linarith
  have hg1 : g ψ₁ = H := by
    refine le_antisymm ?_ h1K.2
    have hca : ContinuousAt g ψ₁ := hg.continuousAt (Ioo_mem_nhds h10 h1H)
    refine le_of_tendsto (hca.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ψ₁))) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < ψ₁ from h10)] with ψ hψ
    exact (hbelow ψ hψ.1 hψ.2).le
  obtain ⟨⟨hΦ10, hΦ1⟩, hT1⟩ := Φ_spec hyp h10 h1H
  have hpos : 0 < N (Φ T ψ₁) ψ₁ := hyp.boundary _ _ hΦ10 hΦ1 hg1 hT1
  have hapsi : a < ψ₁ := by
    by_contra hn
    push Not at hn
    linarith [hneg ψ₁ h10 hn]
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hapsi.le
    ((continuousOn_hN hyp).mono (Icc_subset_Ioo ha0 h1H)) ⟨(hneg a ha0 le_rfl).le, hpos.le⟩
  have hz0' : N (Φ T z) z = 0 := hz0
  have hzψ : z < ψ₁ := by
    rcases hz.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hz0'; linarith
  have hzpos : 0 < z := by linarith [hz.1]
  have hzH : z < H := by linarith
  obtain ⟨⟨hΦz0, hΦz⟩, hTz⟩ := Φ_spec hyp hzpos hzH
  obtain ⟨p, -, hu⟩ := existsUnique hyp
  have e1 := hu (φ₀, ψ₀) ⟨hφ0, hφψ, hψH, hN, hT⟩
  have e2 := hu (Φ T z, z) ⟨hΦz0, hΦz, hzH, hz0', hTz⟩
  have e : (φ₀, ψ₀) = (Φ T z, z) := e1.trans e2.symm
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact hbelow _ hzpos hzψ

end Main

end Skeleton

/-! ## The trigonometric inequality behind the response to the first cut -/

/-- For `0 ≤ φ ≤ ψ`, `φ + ψ ≤ θ/2 ≤ π/4`, the trigonometric part of `∂_φ T` is dominated by the
part of the middle arm that grows from the first cut. -/
theorem trig_cut {θ φ ψ : ℝ} (hθ : θ ≤ π / 2) (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ)
    (hsum : φ + ψ ≤ θ / 2) :
    sin θ / 2 + (sin (ψ - φ) / 2 - sin (θ - φ - ψ) + sin (ψ + φ) - sin (θ + φ - ψ) / 2) ≤
      (ψ - φ) * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2) := by
  have hpi := pi_gt_d2
  have hpi' := pi_lt_d2
  set p := ψ - φ with hp
  set u := ψ + φ with hu
  have hp0 : 0 ≤ p := by linarith
  have hpu : p ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have e1 : θ - φ - ψ = θ - u := by rw [hu]; ring
  have e2 : θ + φ - ψ = θ - p := by rw [hp]; ring
  rw [e1, e2]
  -- (a) `sin θ - sin (θ - p) ≤ p cos (θ - p)`
  have ha : sin θ - sin (θ - p) ≤ p * cos (θ - p) := by
    rw [sin_sub_sin]
    have e3 : (θ - (θ - p)) / 2 = p / 2 := by ring
    have e4 : (θ + (θ - p)) / 2 = θ - p / 2 := by ring
    rw [e3, e4]
    have hs1 : sin (p / 2) ≤ p / 2 := sin_le (by linarith)
    have hs0 : 0 ≤ sin (p / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hc0 : 0 ≤ cos (θ - p / 2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hcc : cos (θ - p / 2) ≤ cos (θ - p) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    nlinarith
  -- (b) `sin p ≤ p`
  have hb : sin p ≤ p := sin_le hp0
  -- (c) `p (cos (θ - u) - 1/2) + sin (θ - u) - sin u ≥ 0`
  have hsu : sin u ≤ sin (θ - u) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hc : p / 2 + sin u - sin (θ - u) ≤ p * cos (θ - u) := by
    by_cases hcos : 1 / 2 ≤ cos (θ - u)
    · nlinarith
    · push Not at hcos
      have hlt : π / 3 < θ - u := by
        by_contra hn
        push Not at hn
        have : cos (π / 3) ≤ cos (θ - u) :=
          cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hn
        rw [cos_pi_div_three] at this
        linarith
      have hsin3 : sin (π / 3) ≤ sin (θ - u) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hlt.le
      rw [sin_pi_div_three] at hsin3
      have h3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hcu0 : 0 ≤ cos (θ - u) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hsu' : sin u ≤ u := sin_le hu0
      nlinarith
  linarith

/-! ## The response of `T` to the first cut -/

/-- **Response to moving the first cut** (Section A.3): for `φ + ψ ≤ θ/2` the derivative of
`T(·, ψ)` at `φ` is at most `−s`. -/
theorem hasDerivAt_Tres_le {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ0 : 0 < φ)
    (hφψ : φ < ψ) (hsum : φ + ψ ≤ θ / 2) :
    ∃ D, HasDerivAt (fun φ => Tres θ φ ψ) D φ ∧ D ≤ -sin θ := by
  have hθπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  have hψ : ψ < θ / 2 := by linarith
  have hmem : (φ, ψ) ∈ Skeleton.tri (θ / 2) := ⟨hφ0.le, hφψ.le, hψ.le, by linarith⟩
  have hm := slope_pos_tri hθ₀ hθπ hmem
  simp only at hm
  have hA := hasDerivAt_dOf (ψ := ψ) hs.ne' hm.ne'
  have hT := hasDerivAt_TC (ψ := ψ) hA
  have heq : (fun φ => Tres θ φ ψ) =ᶠ[nhds φ] fun φ => TC θ φ ψ (dOf θ φ ψ) := by
    filter_upwards [Iio_mem_nhds hφψ] with x hx
    exact Tres_eq_TC hs.ne' (le_of_lt hx) (by linarith)
  refine ⟨_, hT.congr_of_eventuallyEq heq, ?_⟩
  have hB := Bcoef_pos hs hφψ.le
  have hC := Ccoef_nonneg hs hφψ.le (by linarith)
  have hsφ : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ0.le (by linarith)
  have hsχ : 0 ≤ sin (θ - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have ha : 0 < dOf θ φ ψ := by
    rw [dOf]
    refine div_pos ?_ hm
    have h1 : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2 := cos_le_one φ
    have h3 := mul_nonneg hC hsφ
    linarith
  set a := dOf θ φ ψ
  have hQ : 0 ≤ (a * sin φ / 2 + (a * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) *
      sin (θ - φ)) / (sin θ * (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ)) := by
    refine div_nonneg ?_ (mul_pos hs hm).le
    have := mul_nonneg ha.le hsφ
    have := mul_nonneg (add_nonneg (mul_nonneg ha.le hB.le) hC) hsχ
    linarith
  have hS1 := exp_mul_S1_le hθ₀ hθ hφ0.le hφψ.le (by linarith)
  have hmid : ψ - φ ≤ midArm θ φ a ψ := by
    rw [midArm]
    have := F0_ge hθ₀ hθ (φ := φ) hφψ.le
    have := mul_pos (exp_pos (cos θ / sin θ * (ψ - φ))) ha
    linarith
  have hX : 0 < cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2 := by
    have h1 : 0 < cos (θ - φ - ψ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2 : 0 ≤ cos (θ + φ - ψ) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    linarith
  have htrig := trig_cut hθ hφ0.le hφψ.le hsum
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ⟩
  have hka : (cos θ / sin θ * a + 1) * sin θ / 2 = cos θ * a / 2 + sin θ / 2 := by
    field_simp
  have t1 := mul_nonpos_of_nonneg_of_nonpos hQ (sub_nonpos.mpr hS1)
  have t2 : midArm θ φ a ψ * (-cos (θ - φ - ψ) - cos (θ + φ - ψ) / 2) ≤
      -((ψ - φ) * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2)) := by
    nlinarith
  have t3 : 0 ≤ cos θ * a := mul_nonneg hc ha.le
  rw [hka]
  linarith

/-! ## The edge `φ = 0` -/

/-- `F₁(t) ≥ c + t` for `t ≥ 0`. -/
theorem F1_ge {θ y : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hy : 0 ≤ y) :
    cos θ + y ≤ F1 θ y := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ⟩
  have hk : 0 ≤ cos θ / sin θ := div_nonneg hc hs.le
  have hF0 := F0_ge hθ₀ hθ (φ := 0) hy
  have he : 1 ≤ exp (cos θ / sin θ * (y - 0)) := one_le_exp (by positivity)
  have hG : cos θ / sin θ + y ≤ G1 θ y := by
    rw [G1]; nlinarith
  have hs1 := sin_le_one θ
  have hcs : cos θ * sin θ ≤ cos θ / sin θ := by
    rw [le_div_iff₀ hs]
    have : sin θ * sin θ ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  rw [F1, le_div_iff₀ hs]
  nlinarith

/-- `T(0, ψ) ≤ (1 − c)³/12` for `0 ≤ ψ ≤ 1 − c`, `ψ ≤ θ/2`. -/
theorem Tres_zero_le {θ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hψ0 : 0 ≤ ψ)
    (hψ : ψ ≤ θ - ψ) (hA : ψ ≤ 1 - cos θ) : Tres θ 0 ψ ≤ (1 - cos θ) ^ 3 / 12 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  rw [Tres_zero_eq hs.ne' hψ0 hψ]
  set A := 1 - cos θ
  have hle : ∫ y in (0 : ℝ)..ψ, (1 - F1 θ y) * sin y ≤ ∫ y in (0 : ℝ)..ψ, (A - y) * y := by
    refine intervalIntegral.integral_mono_on hψ0
      (Continuous.intervalIntegrable (by have := continuous_G1 θ; unfold F1; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => ?_
    have h1 := F1_ge hθ₀ hθ hy.1
    have h2 : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2, pi_pos])
    have h3 : sin y ≤ y := sin_le hy.1
    have h4 : 0 ≤ A - y := by linarith [hy.2]
    nlinarith
  have hint : ∫ y in (0 : ℝ)..ψ, (A - y) * y = A * ψ ^ 2 / 2 - ψ ^ 3 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => A * y ^ 2 / 2 - y ^ 3 / 3) (fun y _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · ring
    · have h2 := hasDerivAt_pow 2 y
      have h3 := hasDerivAt_pow 3 y
      refine (((h2.const_mul A).div_const 2).sub (h3.div_const 3)).congr_deriv ?_
      push_cast; ring
  have hfin : A * ψ ^ 2 / 2 - ψ ^ 3 / 3 ≤ A ^ 3 / 6 := by
    nlinarith [sq_nonneg (A - ψ), mul_nonneg (sq_nonneg (A - ψ)) (by linarith : 0 ≤ A + 2 * ψ)]
  rw [hint] at hle
  linarith

/-! ## The cubic bound -/

/-- **The cubic bound (A.7)**: a zero of `T` with `0 < φ < ψ`, `φ + ψ < θ/2 ≤ 1 − c` has
`sφ ≤ (1 − c)³/12`. -/
theorem cubic_of_zero {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hA : θ / 2 ≤ 1 - cos θ)
    (hφ0 : 0 < φ) (hφψ : φ < ψ) (hsum : φ + ψ < θ / 2) (hT : Tres θ φ ψ = 0) :
    sin θ * φ ≤ (1 - cos θ) ^ 3 / 12 := by
  have hθπ : θ < π := by linarith [pi_pos]
  set g : ℝ → ℝ := fun x => Tres θ x ψ + sin θ * x with hg
  have hcont : ContinuousOn (fun x => Tres θ x ψ) (Icc 0 φ) := by
    have hmaps : MapsTo (fun x : ℝ => (x, ψ)) (Icc 0 φ) (Skeleton.tri (θ / 2)) :=
      fun x hx => ⟨hx.1, by linarith [hx.2], by linarith, by linarith [hx.2]⟩
    have h := (continuousOn_Tres hθ₀ hθπ).comp
      (continuous_id.prodMk continuous_const).continuousOn hmaps
    exact h.congr fun x _ => by simp only [Function.comp_apply, id]
  have hder : ∀ x ∈ interior (Icc 0 φ),
      ∃ D, HasDerivAt g D x ∧ D ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨D, hD, hDle⟩ := hasDerivAt_Tres_le (φ := x) (ψ := ψ) hθ₀ hθ hx.1 (by linarith [hx.2])
      (by linarith [hx.2])
    exact ⟨D + sin θ * 1, hD.add ((hasDerivAt_id' x).const_mul _), by linarith⟩
  have hanti : AntitoneOn g (Icc 0 φ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 φ)
      (hcont.add (continuousOn_const.mul continuousOn_id)) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨D, hD, -⟩ := hder x hx
      exact hD.differentiableAt.differentiableWithinAt
    · obtain ⟨D, hD, hDle⟩ := hder x hx
      rw [hD.deriv]; exact hDle
  have h := hanti ⟨le_rfl, hφ0.le⟩ ⟨hφ0.le, le_rfl⟩ hφ0.le
  simp only [hg, mul_zero, add_zero, hT, zero_add] at h
  have := Tres_zero_le (ψ := ψ) hθ₀ hθ (by linarith) (by linarith) (by linarith)
  linarith

end AngledSofa.FivePhase

namespace AngledSofa.Acute

open Real Set FivePhase

/-- `θ/2 ≤ 1 − cos θ` above `φ*`. -/
theorem half_le_one_sub_cos {θ : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2) :
    θ / 2 ≤ 1 - cos θ := by
  have hpi := pi_lt_d2
  have hx := x₀_lt_φStar
  have e : cos θ = sin (π / 2 - θ) := by rw [sin_pi_div_two_sub]
  have := sin_le (show 0 ≤ π / 2 - θ by linarith)
  rw [e]; linarith

/-- The hypotheses of the skeleton argument of Appendix A at every `θ ∈ (φ*, π/2]`. -/
theorem skeletonHyp_of {θ : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2) :
    Skeleton.Hyp (θ / 2) (Nres θ) (Tres θ) :=
  have hθ₀ : 0 < θ := φStar_pos'.trans hθ
  skeletonHyp hθ₀ h1 (fun h => zeta_neg_of_gt θ hθ h) (stepThree hθ₀ h1)
    (edgeZero_of_halfMoment hθ₀ h1 (halfMoment_of_phiStar phiStar_existsUnique
      (fun θ h₀ h₁ => zeta_neg_of_gt θ h₀ h₁) θ hθ h1))
    (boundarySign hθ₀ h1) (upwardCrossing hθ₀ h1)

/-- **(V1) of Theorem 10.5.1**: every five-phase root has `φ + ψ < θ/2`. -/
theorem root_sum_lt {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (h : GerverTypeRoot θ φ ψ lam) : φ + ψ < θ / 2 := by
  have hθ₀ : 0 < θ := φStar_pos'.trans hθ
  have hc : acuteTriple θ (φ, ψ, lam) := h
  obtain ⟨hcs, -⟩ := (acuteTriple_iff h1 _).mp hc
  obtain ⟨hφ, hφψ, hψ, hN, hT⟩ := (cutSystem_iff hθ₀ h1 _ _).mp hcs
  exact Skeleton.zero_sum_lt (skeletonHyp_of hθ h1) hφ hφψ hψ hN hT

/-- **The cubic bound (A.7) of Theorem 10.5.1** at every five-phase root. -/
theorem root_cubic {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (h : GerverTypeRoot θ φ ψ lam) : sin θ * φ ≤ (1 - cos θ) ^ 3 / 12 := by
  have hθ₀ : 0 < θ := φStar_pos'.trans hθ
  have hc : acuteTriple θ (φ, ψ, lam) := h
  obtain ⟨hcs, -⟩ := (acuteTriple_iff h1 _).mp hc
  obtain ⟨hφ, hφψ, -, -, hT⟩ := (cutSystem_iff hθ₀ h1 _ _).mp hcs
  exact cubic_of_zero hθ₀ h1 (half_le_one_sub_cos hθ h1) hφ hφψ (root_sum_lt hθ h1 h) hT

/-- **`PhaseCubicBound`**, unconditionally. -/
theorem phaseCubicBound : PhaseCubicBound := by
  intro θ hθ h1
  have hθ₀ : 0 < θ := φStar_pos'.trans hθ
  obtain ⟨p, hp, -⟩ := Skeleton.existsUnique (skeletonHyp_of hθ h1)
  have hc : acuteTriple θ (p.1, p.2, lamOf θ p.1 p.2) :=
    (acuteTriple_iff h1 _).mpr ⟨(cutSystem_iff hθ₀ h1 _ _).mpr hp, rfl⟩
  exact ⟨p.1, p.2, lamOf θ p.1 p.2, hc, root_cubic hθ h1 hc⟩

end AngledSofa.Acute
