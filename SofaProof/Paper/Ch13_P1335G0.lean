import SofaProof.Paper.Ch13_P1335J
import SofaProof.Paper.JordanCurve

/-!
# Proposition 13.3.5 as printed: the hypotheses and their basic consequences

`HypP` bundles exactly the printed hypotheses of Proposition 13.3.5: a balanced datum
(Definition 13.3.1) with `ρ_β ≥ 0`, `ℓ > 0`, (N1) and (N2) of Definition 13.3.4.  Unlike
`P1335.Hyp` it does **not** contain `HeightGraph`.

This file restates, under `HypP`, the facts of `Ch13_P1335.lean`, `Ch13_P1335J.lean` and
`Ch13_P1335Area.lean` whose proofs never used `HeightGraph` (the proofs are the same): the basic
consequences of the balanced datum and of (N1), the phase-I arc, the core wedges, the base, the
slices of the cap and the integrations by parts of the area paragraph.
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono Bornology

set_option linter.unusedSectionVars false

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **The hypotheses of Proposition 13.3.5, as printed**: a balanced datum with `ρ_β ≥ 0`,
`ℓ > 0`, (N1) and (N2). -/
structure HypP (θ : ℝ) (f f' : ℝ → ℝ) (φ ψ : ℝ) (Sb : Set ℝ) : Prop where
  D : BalancedDatum θ f f' φ ψ Sb
  hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t
  hℓ : 0 < ell θ f f'
  n1 : N1 θ φ ψ f f'
  n2 : N2 θ φ ψ f

namespace HypP

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ} (H : HypP θ f f' φ ψ Sb)
include H

/-! ### Basic facts -/

theorem h0 : 0 < θ := H.D.hθ
theorem hπ : θ < π := H.D.hθπ
theorem hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi H.h0 H.hπ
theorem hf : Continuous f := H.D.hf
theorem hφ : 0 < φ := H.D.hφ
theorem hφm : φ < θ / 2 := H.D.hφθ
theorem hφψ : φ < ψ := H.D.hφψ
theorem hψχ : ψ ≤ θ - φ := H.D.hψ
theorem hψ : 0 < ψ := H.hφ.trans H.hφψ
theorem hψθ : ψ < θ := by linarith [H.hψχ, H.hφ]
theorem m_lt_χ : θ / 2 < θ - φ := by linarith [H.hφm]
theorem hℓ0 : 0 ≤ ell θ f f' := H.hℓ.le

theorem Mid_eq : Mid θ f = 2 * Q1 θ f (θ / 2) := H.D.Mid_eq

theorem ED_zero : ED1 θ f 0 = Q1 θ f (θ / 2) - ell θ f f' ∧ ED2 θ f 0 = 0 := by
  obtain ⟨-, -, -, -, -, h, -⟩ := H.D.lemma_13_3_2
  exact h

theorem EB_self : EB1 θ f θ = Q1 θ f (θ / 2) + ell θ f f' ∧ EB2 θ f θ = 0 := by
  obtain ⟨-, -, -, -, -, -, h⟩ := H.D.lemma_13_3_2
  exact h

theorem EB1_eq (x : ℝ) : EB1 θ f x = Mid θ f - ED1 θ f (θ - x) := by
  rw [ED1_eq H.hf, sub_sub_cancel, sub_sub_cancel]

theorem EB2_eq (x : ℝ) : EB2 θ f x = ED2 θ f (θ - x) := by
  rw [ED2_eq H.hf, sub_sub_cancel]

theorem Q1_refl (x : ℝ) : Q1 θ f (θ - x) = Mid θ f - Q1 θ f x := Q1_sub H.hs.ne' H.hf x
theorem Q2_refl (x : ℝ) : Q2 θ f (θ - x) = Q2 θ f x := Q2_sub H.hs.ne' H.hf x

theorem ED_mem {x : ℝ} (hx : x ∈ Icc 0 ψ) : pt (ED1 θ f x) (ED2 θ f x) ∈ sigma θ φ ψ f :=
  Or.inl (Or.inl ⟨x, hx, rfl⟩)
theorem Q_mem {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) : pt (Q1 θ f x) (Q2 θ f x) ∈ sigma θ φ ψ f :=
  Or.inl (Or.inr ⟨x, hx, rfl⟩)
theorem EB_mem {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) : pt (EB1 θ f x) (EB2 θ f x) ∈ sigma θ φ ψ f :=
  Or.inr ⟨x, hx, rfl⟩

/-- The mirror image of a point of `Σ` is in `Σ`. -/
theorem sigma_reflect {x y : ℝ} (h : pt x y ∈ sigma θ φ ψ f) : pt (Mid θ f - x) y ∈ sigma θ φ ψ f := by
  rcases h with (⟨t, ht, e⟩ | ⟨t, ht, e⟩) | ⟨t, ht, e⟩
  · obtain ⟨e1, e2⟩ := pt_inj e
    have := H.EB_mem (x := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [H.EB1_eq, H.EB2_eq, sub_sub_cancel, e1, e2] at this
  · obtain ⟨e1, e2⟩ := pt_inj e
    have := H.Q_mem (x := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [H.Q1_refl, H.Q2_refl, e1, e2] at this
  · obtain ⟨e1, e2⟩ := pt_inj e
    have := H.ED_mem (x := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : ED1 θ f (θ - t) = Mid θ f - EB1 θ f t := by rw [H.EB1_eq]; ring
    have h2 : ED2 θ f (θ - t) = EB2 θ f t := by rw [H.EB2_eq]
    rwa [h1, h2, e1, e2] at this

/-! ### Consequences of (N1) -/

theorem ED_ne_zero {x : ℝ} (hx : x ∈ Ioc 0 ψ) :
    pt (ED1 θ f x) (ED2 θ f x) ≠ pt (ED1 θ f 0) (ED2 θ f 0) := fun e => by
  obtain ⟨e1, e2⟩ := pt_inj e
  have := H.n1.1.1 (Ioc_subset_Icc_self hx) ⟨le_rfl, H.hψ.le⟩ (Prod.ext e1 e2)
  exact hx.1.ne' this

theorem ED_ne_EB {x y : ℝ} (hx : x ∈ Icc 0 ψ) (hy : y ∈ Icc (θ - ψ) θ) :
    pt (ED1 θ f x) (ED2 θ f x) ≠ pt (EB1 θ f y) (EB2 θ f y) := fun e => by
  obtain ⟨e1, e2⟩ := pt_inj e
  exact H.n1.1.2.2.2.2.2.2.2 x hx y hy (Prod.ext e1 e2)

theorem Q_ne_ED0 {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) :
    pt (Q1 θ f x) (Q2 θ f x) ≠ pt (ED1 θ f 0) (ED2 θ f 0) := fun e => by
  obtain ⟨e1, e2⟩ := pt_inj e
  have := (H.n1.1.2.2.2.2.2.1 0 ⟨le_rfl, H.hψ.le⟩ x hx (Prod.ext e1.symm e2.symm)).1
  exact H.hψ.ne this

theorem Q_ne_EBθ {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) :
    pt (Q1 θ f x) (Q2 θ f x) ≠ pt (EB1 θ f θ) (EB2 θ f θ) := fun e => by
  obtain ⟨e1, e2⟩ := pt_inj e
  have := (H.n1.1.2.2.2.2.2.2.1 θ ⟨by linarith [H.hψ], le_rfl⟩ x hx
    (Prod.ext e1.symm e2.symm)).1
  linarith [H.hψ]

/-- The D-tail after its first point lies in the open rectangle. -/
theorem rectED {x : ℝ} (hx : x ∈ Ioc 0 ψ) :
    ED1 θ f x ∈ Ioo (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f') ∧
      ED2 θ f x ∈ Ioo 0 1 := by
  have := H.n1.2 _ (H.ED_mem (Ioc_subset_Icc_self hx)) (H.ED_ne_zero hx)
    (H.ED_ne_EB (Ioc_subset_Icc_self hx) ⟨by linarith [H.hψ], le_rfl⟩)
  simpa using this

/-- The core lies in the open rectangle. -/
theorem rectQ {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) :
    Q1 θ f x ∈ Ioo (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f') ∧
      Q2 θ f x ∈ Ioo 0 1 := by
  have := H.n1.2 _ (H.Q_mem hx) (H.Q_ne_ED0 hx) (H.Q_ne_EBθ hx)
  simpa using this

/-- **The D-tail lies strictly left of the axis** (from (N1): a crossing of the axis would be a
common point of the two tails). -/
theorem ED1_lt_x0 {x : ℝ} (hx : x ∈ Icc 0 ψ) : ED1 θ f x < Q1 θ f (θ / 2) := by
  by_contra hle
  push Not at hle
  have h0 : ED1 θ f 0 < Q1 θ f (θ / 2) := by rw [H.ED_zero.1]; linarith [H.hℓ]
  obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc hx.1 (continuous_ED1 (θ := θ) H.hf).continuousOn
    ⟨h0.le, hle⟩
  have hcψ : c ∈ Icc 0 ψ := ⟨hc.1, hc.2.trans hx.2⟩
  refine H.ED_ne_EB hcψ (y := θ - c) ⟨by linarith [hcψ.2], by linarith [hc.1]⟩ ?_
  rw [H.EB1_eq, H.EB2_eq, sub_sub_cancel, hcv, H.Mid_eq]
  congr 1; ring

/-- **The left half of the core lies strictly left of the axis**, except at the apex (from
(N1): a crossing of the axis would be a double point of the core). -/
theorem Q1_lt_x0 {x : ℝ} (hx : x ∈ Ioc (θ / 2) (θ - φ)) : Q1 θ f x < Q1 θ f (θ / 2) := by
  by_contra hle
  push Not at hle
  have hχ : Q1 θ f (θ - φ) < Q1 θ f (θ / 2) := by
    rw [← H.D.junction1]; exact H.ED1_lt_x0 ⟨H.hψ.le, le_rfl⟩
  obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc' hx.2 (continuous_Q1 (θ := θ) H.hf).continuousOn
    ⟨hχ.le, hle⟩
  have hcm : θ / 2 < c := hx.1.trans_le hc.1
  have hcI : c ∈ Icc φ (θ - φ) := ⟨by linarith [H.hφm], hc.2⟩
  have hcI' : θ - c ∈ Icc φ (θ - φ) := ⟨by linarith [hc.2], by linarith [H.hφm]⟩
  have := H.n1.1.2.1 hcI hcI' (by
    simp only [H.Q1_refl, H.Q2_refl, hcv, H.Mid_eq, Prod.mk.injEq, and_true]; ring)
  linarith

/-! ### Heights -/

theorem ED2_zero : ED2 θ f 0 = 0 := H.ED_zero.2

theorem E_eq : ED2 θ f ψ = Q2 θ f (θ - φ) := H.D.junction2


/-- On phase I the D-tail is the circular arc `E_D(t) = E_D(0) + (sin t, 1 - cos t)/2`, of radius
`1/2` (`ρ_β = 1/2`). -/
theorem ED_phaseI {t : ℝ} (ht : t ∈ Icc 0 φ) :
    ED1 θ f t = ED1 θ f 0 + sin t / 2 ∧ ED2 θ f t = (1 - cos t) / 2 := by
  have htθ : t ≤ θ := ht.2.trans (by linarith [H.hφm, H.hφ])
  obtain ⟨h1, h2⟩ := H.D.ED_diff le_rfl ht.1 htθ
  have e : ∀ w : ℝ → ℝ, ∫ r in (0 : ℝ)..t, (1 - rhoB θ φ ψ f r) * w r =
      ∫ r in (0 : ℝ)..t, 1 / 2 * w r :=
    fun w => integral_congr_Ioo ht.1 fun r hr => by rw [H.D.rhoB_I (hr.2.trans_le ht.2)]; ring
  rw [e cos, intervalIntegral.integral_const_mul, integral_cos, sin_zero] at h1
  rw [e sin, intervalIntegral.integral_const_mul, integral_sin, cos_zero, H.ED2_zero] at h2
  constructor <;> linarith

theorem Q2_core_pos {κ : ℝ} (hκ : κ ∈ Icc φ (θ - φ)) : 0 < Q2 θ f κ := (H.rectQ hκ).2.1

theorem continuousOn_coreMid : ContinuousOn (coreMid θ f) (Icc φ (θ - φ)) := by
  have hQ1 : Continuous (Q1 θ f) := continuous_Q1 H.hf
  have hQ2 : Continuous (Q2 θ f) := continuous_Q2 H.hf
  have hs : ∀ κ ∈ Icc φ (θ - φ), sin κ ≠ 0 := fun κ hκ =>
    (sin_pos_of_pos_of_lt_pi (by linarith [hκ.1, H.hφ]) (by linarith [hκ.2, H.hπ, H.hφ])).ne'
  have hs' : ∀ κ ∈ Icc φ (θ - φ), sin (θ - κ) ≠ 0 := fun κ hκ =>
    (sin_pos_of_pos_of_lt_pi (by linarith [hκ.2, H.hφ]) (by linarith [hκ.1, H.hπ,
      H.hφ])).ne'
  unfold coreMid Lw Rw
  refine ContinuousOn.div_const (ContinuousOn.add (hQ1.continuousOn.add ?_)
    (hQ1.continuousOn.sub ?_)) 2
  · exact ContinuousOn.div (Continuous.continuousOn (by fun_prop)) continuous_sin.continuousOn hs
  · exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) hs'

theorem coreMid_mem {κ : ℝ} (hκ : κ ∈ Icc φ (θ - φ)) :
    InWedge θ f κ (coreMid θ f κ) (Q2 θ f κ / 2) := by
  have hq := H.Q2_core_pos hκ
  have hκI : κ ∈ Ioo 0 θ := ⟨by linarith [hκ.1, H.hφ], by linarith [hκ.2, H.hφ]⟩
  have hLR := Lw_lt_Rw (f := f) H.h0 H.hπ hκI (y := Q2 θ f κ / 2) (by linarith)
  exact (inWedge_iff_slice H.h0 H.hπ hκI _ _).2 ⟨by unfold coreMid; linarith,
    by unfold coreMid; linarith⟩


theorem rect_mem {x y : ℝ}
    (hx : x ∈ Icc (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f'))
    (hy : y ∈ Icc (0 : ℝ) 1) : pt x y ∈ cap θ f := by
  obtain ⟨-, -, -, -, -, -, hR⟩ := H.D.lemma_13_3_3 H.hρ H.hℓ0
  exact hR ⟨by simpa [ell] using hx, by simpa using hy⟩

theorem rect_inCap {x y : ℝ}
    (hx : x ∈ Icc (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f'))
    (hy : y ∈ Icc (0 : ℝ) 1) : InCap θ f x y := by
  have := H.rect_mem hx hy
  simpa only [cap, mem_ofPred_eq, pt_zero, pt_one] using this


theorem mem_base_iff (p : E2) :
    p ∈ base θ f ↔ p 1 = 0 ∧ Q1 θ f (θ / 2) - ell θ f f' ≤ p 0 ∧
      p 0 ≤ Q1 θ f (θ / 2) + ell θ f f' := by
  have hl := H.hℓ
  rw [base, H.ED_zero.1, H.ED_zero.2, H.EB_self.1, H.EB_self.2]
  constructor
  · intro hz
    obtain ⟨h1, h2, h3⟩ := seg_h hz
    exact ⟨h1, by rwa [min_eq_left (by linarith)] at h2, by rwa [max_eq_right (by linarith)] at h3⟩
  · rintro ⟨h1, h2, h3⟩
    have e := mem_segment_capPt_iff (a := Q1 θ f (θ / 2) - ell θ f f')
      (b := Q1 θ f (θ / 2) + ell θ f f') (c := 0) (by linarith) p
    exact e.2 ⟨h1, h2, h3⟩

theorem mem_baseO_iff (p : E2) :
    p ∈ baseO θ f ↔ p 1 = 0 ∧ Q1 θ f (θ / 2) - ell θ f f' < p 0 ∧
      p 0 < Q1 θ f (θ / 2) + ell θ f f' := by
  have hlt : Q1 θ f (θ / 2) - ell θ f f' < Q1 θ f (θ / 2) + ell θ f f' := by linarith [H.hℓ]
  rw [baseO, H.ED_zero.1, H.ED_zero.2, H.EB_self.1, H.EB_self.2]
  generalize Q1 θ f (θ / 2) - ell θ f f' = a at hlt ⊢
  generalize Q1 θ f (θ / 2) + ell θ f f' = c at hlt ⊢
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
    obtain rfl : u = 1 - v := by linarith
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    have hca : c - a ≠ 0 := by linarith
    refine ⟨(c - p 0) / (c - a), (p 0 - a) / (c - a), div_pos (by linarith) (by linarith),
      div_pos (by linarith) (by linarith), by field_simp; ring, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
      field_simp; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one, h1]
      ring

theorem baseO_subset_base : baseO θ f ⊆ base θ f := openSegment_subset_segment ℝ _ _

/-! ### Derivatives off the breaks -/

theorem dED2 {r : ℝ} (hr : r ∈ Ioo 0 θ \ (Sb ∪ (fun r => θ - r) '' Sb)) :
    HasDerivAt (ED2 θ f) ((1 - rhoB θ φ ψ f r) * sin r) r := by
  obtain ⟨hfa, hgb⟩ := hasDerivAt_pair H.D.hd hr
  have h := ((lemma_13_2_4_c H.D.hs H.D.hf).2.2 hfa hgb).2.2.2
  rw [← H.D.hrho r hr]
  exact h

theorem dCb1 {r : ℝ} (hr : r ∈ Ioo 0 θ \ (Sb ∪ (fun r => θ - r) '' Sb)) :
    HasDerivAt (Cb1 θ f) (-(rhoB θ φ ψ f r * cos r)) r := by
  have h := H.D.hasDerivAt_Cb1 hr
  rw [H.D.hrho r hr, mul_neg] at h
  exact h

theorem dCb2 {r : ℝ} (hr : r ∈ Ioo 0 θ \ (Sb ∪ (fun r => θ - r) '' Sb)) :
    HasDerivAt (Cb2 θ f) (-(rhoB θ φ ψ f r * sin r)) r := by
  have h := H.D.hasDerivAt_Cb2 hr
  rw [H.D.hrho r hr, mul_neg] at h
  exact h

/-! ### The cap -/

theorem Cb2_zero : Cb2 θ f 0 = 1 := H.D.lemma_13_3_2.2.1.2
theorem Cb2_self : Cb2 θ f θ = 0 := H.D.lemma_13_3_2.2.2.2.1.2

theorem Cb1_zero : Cb1 θ f 0 = Q1 θ f (θ / 2) - ell θ f f' := H.D.lemma_13_3_2.2.1.1

theorem Cb2_anti : AntitoneOn (Cb2 θ f) (Icc 0 θ) := by
  intro a ha b hb hab
  have h := H.D.Cb_diff ha.1 hab hb.2 0 1
  have hle : ∫ r in a..b, rhoB θ φ ψ f r * (-cos r * 0 - sin r * 1) ≤ 0 := by
    refine integral_nonpos_Icc hab fun r hr => ?_
    have hr' : r ∈ Icc 0 θ := ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
    have := H.D.rhoB_nonneg_Icc H.hρ hr'
    have := sin_nonneg_of_nonneg_of_le_pi hr'.1 (hr'.2.trans H.hπ.le)
    nlinarith
  linarith

theorem image_Cb2 : Cb2 θ f '' Icc 0 θ = Icc 0 1 := by
  rw [(continuous_Cb2 (θ := θ) H.hf).continuousOn.image_Icc_of_antitoneOn H.h0.le H.Cb2_anti,
    H.Cb2_self, H.Cb2_zero]

/-- **The slices of the cap** (Lemma 13.3.3): for `0 < r ≤ θ`, the slice of `K` at the height
`c_β₂(r)` is `[c_β₁(r), M - c_β₁(r)]`. -/
theorem inCap_iff_of {r : ℝ} (hr : r ∈ Ioc 0 θ) (x : ℝ) :
    InCap θ f x (Cb2 θ f r) ↔ Cb1 θ f r ≤ x ∧ x ≤ Mid θ f - Cb1 θ f r := by
  set y := Cb2 θ f r
  have hrθ : r ∈ Icc 0 θ := ⟨hr.1.le, hr.2⟩
  have hy := H.D.Cb2_mem H.hρ hrθ
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr.1 (hr.2.trans_lt H.hπ)
  have hb : ∀ x t, bval θ f t x y = bval θ f t (Cb1 θ f r) (Cb2 θ f r) - (x - Cb1 θ f r) * sin t :=
    fun x t => by rw [bval_sub θ f t x y (Cb1 θ f r) (Cb2 θ f r), sub_self, zero_mul, add_zero]
  have key : ∀ x', (∀ t ∈ Icc 0 θ, bval θ f t x' y ≤ 0) ↔ Cb1 θ f r ≤ x' := fun x' => by
    constructor
    · intro h
      have := h r hrθ
      rw [hb, bval_Cb_self, zero_sub] at this
      nlinarith
    · intro h t ht
      rw [hb]
      have := H.D.cap_bval_Cb_le H.hρ hrθ ht
      have := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans H.hπ.le)
      nlinarith
  have hmir : (∀ t ∈ Icc 0 θ, aval θ f t x y ≤ 0) ↔
      ∀ t ∈ Icc 0 θ, bval θ f t (Mid θ f - x) y ≤ 0 := by
    constructor
    · intro h t ht
      have := h (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rwa [aval_eq_bval H.hf, sub_sub_cancel] at this
    · intro h t ht
      rw [aval_eq_bval H.hf]
      exact h _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsplit : (∀ t ∈ Icc 0 θ, aval θ f t x y ≤ 0 ∧ bval θ f t x y ≤ 0) ↔
      (∀ t ∈ Icc 0 θ, aval θ f t x y ≤ 0) ∧ ∀ t ∈ Icc 0 θ, bval θ f t x y ≤ 0 :=
    ⟨fun h => ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩,
      fun h t ht => ⟨h.1 t ht, h.2 t ht⟩⟩
  rw [InCap, hsplit, hmir, key, key]
  constructor
  · rintro ⟨-, -, h1, h2⟩; exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨hy.1, hy.2, by linarith, h1⟩

/-- The left end of the cap slice does not depend on the time chosen. -/
theorem Cb1_eq_of_Cb2_eq {r r' : ℝ} (hr : r ∈ Ioc 0 θ) (hr' : r' ∈ Ioc 0 θ)
    (e : Cb2 θ f r = Cb2 θ f r') : Cb1 θ f r = Cb1 θ f r' := by
  have m : ∀ s ∈ Ioc 0 θ, InCap θ f (Cb1 θ f s) (Cb2 θ f s) := fun s hs =>
    H.D.inCap_Cb H.hρ H.hℓ0 ⟨hs.1.le, hs.2⟩
  have h1 := ((H.inCap_iff_of hr' _).1 (e ▸ m r hr)).1
  have h2 := ((H.inCap_iff_of hr _).1 (e.symm ▸ m r' hr')).1
  linarith

theorem exists_time {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : y ∈ Cb2 θ f '' Ioc 0 θ := by
  have : y ∈ Cb2 θ f '' Icc 0 θ := by rw [H.image_Cb2]; exact ⟨hy.1, hy.2.le⟩
  obtain ⟨r, hr, e⟩ := this
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => ?_, hr.2⟩, e⟩
  rw [← h, H.Cb2_zero] at e
  exact hy.2.ne e.symm

theorem capLeft_eq {r : ℝ} (hr : r ∈ Ioc 0 θ) : capLeft θ f (Cb2 θ f r) = Cb1 θ f r := by
  have hm : Cb2 θ f r ∈ Cb2 θ f '' Ioc 0 θ := ⟨r, hr, rfl⟩
  exact H.Cb1_eq_of_Cb2_eq (Function.invFunOn_mem hm) hr (Function.invFunOn_eq hm)

theorem inCap_iff {x y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    InCap θ f x y ↔ capLeft θ f y ≤ x ∧ x ≤ Mid θ f - capLeft θ f y := by
  obtain ⟨r, hr, rfl⟩ := H.exists_time hy
  rw [H.capLeft_eq hr]
  exact H.inCap_iff_of hr x

theorem capLeft_le {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    capLeft θ f y ≤ Q1 θ f (θ / 2) - ell θ f f' :=
  ((H.inCap_iff hy).1 (H.rect_inCap ⟨le_rfl, by linarith [H.hℓ]⟩ ⟨hy.1, hy.2.le⟩)).1

theorem cap_integral :
    IntegrableOn (fun y => Mid θ f / 2 - capLeft θ f y) (Icc 0 1) ∧
      ∫ y in Icc (0 : ℝ) 1, (Mid θ f / 2 - capLeft θ f y) =
        ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t) := by
  set B := Sb ∪ (fun r => θ - r) '' Sb
  have hB : B.Countable := H.D.breaks_countable
  set s := Ioo 0 θ \ B
  have hs : MeasurableSet s := measurableSet_Ioo.diff hB.measurableSet
  have hss : s ⊆ Icc 0 θ := sdiff_subset.trans Ioo_subset_Icc_self
  have hf' : ∀ x ∈ s, HasDerivWithinAt (Cb2 θ f) (-(rhoB θ φ ψ f x * sin x)) s x := fun x hx =>
    (H.dCb2 hx).hasDerivWithinAt
  have hms : AntitoneOn (Cb2 θ f) s := H.Cb2_anti.mono hss
  have hae : (Cb2 θ f '' s : Set ℝ) =ᵐ[volume] Icc 0 1 := H.image_Cb2 ▸ image_diff_ae_eq hB
  set G := fun y => Mid θ f / 2 - capLeft θ f y
  have hGh : EqOn (fun x => (-(-(rhoB θ φ ψ f x * sin x))) • G (Cb2 θ f x))
      (fun x => rhoB θ φ ψ f x * (sin x * (Mid θ f / 2 - Cb1 θ f x))) s := fun x hx => by
    simp only [G, smul_eq_mul, neg_neg, H.capLeft_eq ⟨hx.1.1, hx.1.2.le⟩]; ring
  have hw : Continuous fun x => sin x * (Mid θ f / 2 - Cb1 θ f x) := by
    have := continuous_Cb1 (θ := θ) H.hf; fun_prop
  have hint : IntegrableOn (fun x => rhoB θ φ ψ f x * (sin x * (Mid θ f / 2 - Cb1 θ f x)))
      (Ioc 0 θ) :=
    (H.D.intervalIntegrable_rhoB_mul' hw ⟨le_rfl, H.h0.le⟩ ⟨H.h0.le, le_rfl⟩).1
  have hsI : s ⊆ Ioc 0 θ := sdiff_subset.trans Ioo_subset_Ioc_self
  constructor
  · rw [← integrableOn_congr_set_ae hae,
      integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn hs hf' hms]
    exact (hint.mono_set hsI).congr_fun hGh.symm hs
  · rw [← setIntegral_congr_set hae, integral_image_eq_integral_deriv_smul_of_antitoneOn hs hf' hms,
      setIntegral_congr_fun hs hGh, setIntegral_congr_set (Ioo_diff_ae_eq_Icc hB),
      intervalIntegral.integral_of_le H.h0.le, integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring



/-! ### The area identity (the area paragraph of Proposition 13.3.5)

The paper groups the boundary terms traced at the same time and measures them from `q(t)`.  In
slice form this is an integration by parts in each of the three slice integrals; writing
`z - O = (z - q) + (q - O)` with `O = (x₀, 0)`, the outer arc contributes `ρ_β (1 + w)` with
`w = (q - O) · u_β` (`wq`), the tail `-(1 - ρ_β) w`, and the core `F w` after symmetrization;
the balance law (13.3) cancels the `w` terms and leaves `ρ_β` and the half-width
`ℓ = ∫ ρ_β cos t` (Lemma 13.3.2). -/

theorem cb_id (t : ℝ) :
    -(Cb1 θ f t - Mid θ f / 2) * sin t + Cb2 θ f t * cos t = 1 + SliceHyp.wq θ f t := by
  simp only [SliceHyp.wq, Cb1, Q1, Cb2, Q2]
  linear_combination sin_sq_add_cos_sq t

theorem ed_id (t : ℝ) :
    (ED1 θ f t - Mid θ f / 2) * sin t - ED2 θ f t * cos t = -SliceHyp.wq θ f t := by
  simp only [SliceHyp.wq, ED1, ED2, Cb1, Q1, Cb2, Q2]; ring

theorem wq_sub (t : ℝ) :
    SliceHyp.wq θ f (θ - t) =
      (Q1 θ f t - Mid θ f / 2) * sin (θ - t) + Q2 θ f t * cos (θ - t) := by
  simp only [SliceHyp.wq, Q1_sub H.hs.ne' H.hf, Q2_sub H.hs.ne' H.hf]; ring

theorem continuous_wq : Continuous (SliceHyp.wq θ f) := by
  have := continuous_Q1 (θ := θ) H.hf
  have := continuous_Q2 (θ := θ) H.hf
  unfold SliceHyp.wq; fun_prop

theorem mem0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, H.h0.le⟩
theorem memθ : θ ∈ Icc 0 θ := ⟨H.h0.le, le_rfl⟩
theorem memχ : θ - φ ∈ Icc 0 θ := ⟨by linarith [H.m_lt_χ, H.h0], by linarith [H.hφ]⟩
theorem memψ : ψ ∈ Icc 0 θ := ⟨H.hψ.le, H.hψθ.le⟩

/-- The cap integral by parts. -/
theorem A_eq :
    ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t) =
      1 / 2 * (∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * 1) +
      1 / 2 * (∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * SliceHyp.wq θ f t) +
      1 / 2 * (Mid θ f / 2 - Cb1 θ f 0) := by
  have hC1 := continuous_Cb1 (θ := θ) H.hf
  have hC2 := continuous_Cb2 (θ := θ) H.hf
  set kA := fun t => -(cos t * Cb2 θ f t) - (Cb1 θ f t - Mid θ f / 2) * sin t
  have hkA : Continuous kA := by simp only [kA]; fun_prop
  have hΦ := integral_eq_sub_off (F := fun t => (Cb1 θ f t - Mid θ f / 2) * Cb2 θ f t)
    (F' := fun t => rhoB θ φ ψ f t * kA t) H.D.breaks_countable H.h0.le (by fun_prop)
    (fun x hx hB => (((H.dCb1 ⟨hx, hB⟩).sub_const (Mid θ f / 2)).mul
      (H.dCb2 ⟨hx, hB⟩)).congr_deriv (by simp only [kA]; ring))
    (H.D.intervalIntegrable_rhoB_mul' hkA H.mem0 H.memθ)
  simp only [H.Cb2_self, H.Cb2_zero] at hΦ
  have ii := fun {w : ℝ → ℝ} (hw : Continuous w) =>
    H.D.intervalIntegrable_rhoB_mul' hw H.mem0 H.memθ
  have e : ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t) =
      ∫ t in (0 : ℝ)..θ, (1 / 2 * (rhoB θ φ ψ f t * 1) +
        1 / 2 * (rhoB θ φ ψ f t * SliceHyp.wq θ f t) + 1 / 2 * (rhoB θ φ ψ f t * kA t)) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [kA]; linear_combination (rhoB θ φ ψ f t / 2) * H.cb_id t
  rw [e, intervalIntegral.integral_add (((ii continuous_const).const_mul
      _).add ((ii H.continuous_wq).const_mul _)) ((ii hkA).const_mul _),
    intervalIntegral.integral_add ((ii continuous_const).const_mul _)
      ((ii H.continuous_wq).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hΦ]
  ring

/-- The tail integral by parts. -/
theorem B_eq :
    ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t) =
      1 / 2 * (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * SliceHyp.wq θ f t) -
      1 / 2 * ((ED1 θ f ψ - Mid θ f / 2) * ED2 θ f ψ) := by
  have hE1 := continuous_ED1 (θ := θ) H.hf
  have hE2 := continuous_ED2 (θ := θ) H.hf
  set kB := fun t => cos t * ED2 θ f t + (ED1 θ f t - Mid θ f / 2) * sin t
  have hkB : Continuous kB := by simp only [kB]; fun_prop
  have ii := fun {w : ℝ → ℝ} (hw : Continuous w) =>
    H.D.intervalIntegrable_one_sub_rhoB_mul hw H.mem0 H.memψ
  have hΨ := integral_eq_sub_off (F := fun t => (ED1 θ f t - Mid θ f / 2) * ED2 θ f t)
    (F' := fun t => (1 - rhoB θ φ ψ f t) * kB t) H.D.breaks_countable H.hψ.le (by fun_prop)
    (fun x hx hB => (((H.D.hasDerivAt_ED1 ⟨⟨hx.1, hx.2.trans H.hψθ⟩, hB⟩).sub_const
      (Mid θ f / 2)).mul (H.dED2 ⟨⟨hx.1, hx.2.trans H.hψθ⟩, hB⟩)).congr_deriv
        (by simp only [kB]; ring))
    (ii hkB)
  simp only [H.ED2_zero, mul_zero, sub_zero] at hΨ
  have e : ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t) =
      ∫ t in (0 : ℝ)..ψ, (1 / 2 * ((1 - rhoB θ φ ψ f t) * SliceHyp.wq θ f t) -
        1 / 2 * ((1 - rhoB θ φ ψ f t) * kB t)) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [kB]; linear_combination (-(1 - rhoB θ φ ψ f t) / 2) * H.ed_id t
  rw [e, intervalIntegral.integral_sub ((ii H.continuous_wq).const_mul _)
      ((ii hkB).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hΨ]

/-- The core integral by parts, symmetrized. -/
theorem C_eq :
    ∫ t in (θ / 2)..(θ - φ),
        -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) =
      1 / 2 * (∫ t in φ..(θ - φ), Fa θ f t * SliceHyp.wq θ f t) +
      1 / 2 * ((Q1 θ f (θ - φ) - Mid θ f / 2) * Q2 θ f (θ - φ)) := by
  have hQ1 := continuous_Q1 (θ := θ) H.hf
  have hQ2 := continuous_Q2 (θ := θ) H.hf
  have hF := continuous_Fa (θ := θ) H.hf
  have hG := continuous_Ga (θ := θ) H.hf
  have hw := H.continuous_wq
  set kL := fun t => (-(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t) * Q2 θ f t +
    (Q1 θ f t - Mid θ f / 2) * (Ga θ f t * sin (θ - t) - Fa θ f t * sin t)
  have hkL : Continuous kL := by simp only [kL]; fun_prop
  have hΛ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (Q1 θ f t - Mid θ f / 2) * Q2 θ f t) (f' := kL)
    (fun x _ => (((hasDerivAt_Q1 H.hs.ne' H.hf x).sub_const (Mid θ f / 2)).mul
      (hasDerivAt_Q2 H.hs.ne' H.hf x)).congr_deriv (by simp only [kL]))
    (hkL.intervalIntegrable (θ / 2) (θ - φ))
  have hhalf : Q1 θ f (θ / 2) = Mid θ f / 2 := by rw [H.Mid_eq]; ring
  simp only [hhalf, sub_self, zero_mul, sub_zero] at hΛ
  have hk : Continuous fun t => Fa θ f t * SliceHyp.wq θ f t := by fun_prop
  have e : ∫ t in (θ / 2)..(θ - φ),
        -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) =
      ∫ t in (θ / 2)..(θ - φ), (1 / 2 * (Fa θ f t * SliceHyp.wq θ f t +
        Fa θ f (θ - t) * SliceHyp.wq θ f (θ - t)) + 1 / 2 * kL t) :=
    intervalIntegral.integral_congr fun t _ => by
      rw [H.wq_sub t, ← Ga_eq]; simp only [kL, SliceHyp.wq]; ring
  have hk' : Continuous fun t => Fa θ f (θ - t) * SliceHyp.wq θ f (θ - t) :=
    hk.comp (continuous_const.sub continuous_id)
  rw [e, intervalIntegral.integral_add
      (((hk.intervalIntegrable _ _).add (hk'.intervalIntegrable _ _)).const_mul _)
      ((hkL.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    H.D.sym_sum (k := fun t => Fa θ f t * SliceHyp.wq θ f t) hk, hΛ]

/-- **The area identity**: the slice integrals give `∫_0^θ ρ_β (1 + cos t)`. -/
theorem area_identity :
    2 * (∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t)) -
      2 * ((∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t)) +
        ∫ t in (θ / 2)..(θ - φ),
          -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t)) =
      ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * (1 + cos t) := by
  rw [H.A_eq, H.B_eq, H.C_eq, ← H.D.junction1, ← H.D.junction2]
  have hb := H.D.balance H.continuous_wq
  have hwt : ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * SliceHyp.wq θ f t =
      ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * SliceHyp.wq θ f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ - φ)
      (H.D.intervalIntegrable_rhoB_mul' H.continuous_wq H.mem0 H.memχ)
      (H.D.intervalIntegrable_rhoB_mul' H.continuous_wq H.memχ H.memθ),
      H.D.integral_rhoB_tail, add_zero]
  have hl : Mid θ f / 2 - Cb1 θ f 0 = ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * cos t := by
    rw [H.Cb1_zero, H.Mid_eq, ell, H.D.integral_rhoBeta_mul]; ring
  have e : ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * (1 + cos t) =
      (∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * 1) +
        ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * cos t := by
    rw [← intervalIntegral.integral_add
      (H.D.intervalIntegrable_rhoB_mul' continuous_const H.mem0 H.memθ)
      (H.D.intervalIntegrable_rhoB_mul' continuous_cos H.mem0 H.memθ)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [e, hwt, ← hl]
  linarith


end HypP

end AngledSofa.Ch13.P1335
