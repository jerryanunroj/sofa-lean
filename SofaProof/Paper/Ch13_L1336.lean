import SofaProof.Paper.Ch13_L1333

/-!
# Lemma 13.3.6 (A common rectangle for the core and tails) for a general balanced datum

Let `(f; φ, ψ)` be a balanced datum (`Ch13.BalancedDatum`) with `χ = θ - φ` and `m = θ/2`.
Suppose `F, G > 0` in the open core `(φ, χ)`, `G ≥ F` on `[φ, m]`, `F(m) < 1`, and
`1/2 ≤ ρ_β < 1` a.e. on `[0, max(ψ, m)]`. If `ρ_β ≤ C` a.e. on `[0, χ]` and
`sin φ > C (χ - π/2)₊²` (13.5), then `ℓ > 0` and the core `q([φ, χ])` lies in
`(x₀ - ℓ, x₀ + ℓ) × (0, 1)`. The `D`-tail `E_D([0, ψ])` rises strictly from `E_D(0)` and
thereafter lies in `(x₀ - ℓ, x₀) × (0, 1)`. The `B`-tail is its reflection.

The density hypotheses are imposed almost everywhere, as in the paper, on the table
`ObtuseMono.rhoB` of the datum (which agrees with `ρ_β` off the countable set of breaks).
Here `x₀ = q₁(θ/2)` and `ℓ = ∫_0^θ ρ_β cos t dt` as in Lemma 13.3.2.
-/

noncomputable section

namespace AngledSofa

namespace Ch13

open Real Set MeasureTheory FiveSofa ObtuseMono Filter Topology
open scoped Interval

theorem ae_Icc_of_ae_Ioo {P : ℝ → Prop} {a b : ℝ} (h : ∀ᵐ t, t ∈ Ioo a b → P t) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), P t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h, ae_ne_real a, ae_ne_real b] with t h ha hb ht
  exact h ⟨lt_of_le_of_ne ht.1 (Ne.symm ha), lt_of_le_of_ne ht.2 hb⟩

theorem ae_Ioo_mono {P : ℝ → Prop} {a b a' b' : ℝ} (h : ∀ᵐ t, t ∈ Ioo a b → P t) (ha : a ≤ a')
    (hb : b' ≤ b) : ∀ᵐ t, t ∈ Ioo a' b' → P t := by
  filter_upwards [h] with t h ht
  exact h ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩

theorem integral_nonneg_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ᵐ t, t ∈ Ioo a b → 0 ≤ g t) : 0 ≤ ∫ t in a..b, g t :=
  intervalIntegral.integral_nonneg_of_ae_restrict hab (ae_Icc_of_ae_Ioo h)

theorem integral_mono_Ioo {g k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hk : IntervalIntegrable k volume a b)
    (h : ∀ᵐ t, t ∈ Ioo a b → g t ≤ k t) : ∫ t in a..b, g t ≤ ∫ t in a..b, k t :=
  intervalIntegral.integral_mono_ae_restrict hab hg hk (ae_Icc_of_ae_Ioo h)

theorem integral_pos_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : IntervalIntegrable g volume a b) (h : ∀ᵐ t, t ∈ Ioo a b → 0 < g t) :
    0 < ∫ t in a..b, g t := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ι a b)] g := by
    rw [uIoc_of_le hab.le, EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h, ae_ne_real b] with t h hb ht
    exact (h ⟨ht.1, lt_of_le_of_ne ht.2 hb⟩).le
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn hg]
  refine ⟨hab, ?_⟩
  have hsub : (Ioo a b : Set ℝ) ≤ᵐ[volume] (Function.support g ∩ Ioc a b : Set ℝ) :=
    h.mono fun t ht hts => ⟨(ht hts).ne', Ioo_subset_Ioc_self hts⟩
  refine lt_of_lt_of_le ?_ (measure_mono_ae hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (by linarith)

/-- The loss weight `(-cos t)₊`. -/
def negCos (t : ℝ) : ℝ := max (-cos t) 0

theorem continuous_negCos : Continuous negCos := by unfold negCos; fun_prop

theorem negCos_nonneg (t : ℝ) : 0 ≤ negCos t := le_max_right _ _

theorem neg_negCos_le_cos (t : ℝ) : -negCos t ≤ cos t := by
  unfold negCos; have := le_max_left (-cos t) 0; linarith

/-- `∫_0^χ (-cos t)₊ dt ≤ (χ - π/2)₊² / 2` for `0 ≤ χ ≤ π`. -/
theorem integral_negCos_le {χ : ℝ} (h0 : 0 ≤ χ) (hπ : χ ≤ π) :
    ∫ t in (0 : ℝ)..χ, negCos t ≤ max (χ - π / 2) 0 ^ 2 / 2 := by
  have hzero : ∀ a b : ℝ, 0 ≤ a → b ≤ π / 2 → a ≤ b →
      ∫ t in a..b, negCos t = 0 := by
    intro a b ha hb hab
    rw [integral_congr_Ioo hab (k := fun _ => 0) fun t ht => by
      have hc : 0 ≤ cos t := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1, pi_pos])
        (by linarith [ht.2])
      unfold negCos
      exact max_eq_right (by linarith)]
    simp
  rcases le_total χ (π / 2) with hχ | hχ
  · rw [hzero 0 χ le_rfl hχ h0]
    positivity
  · have hi : ∀ a b : ℝ, IntervalIntegrable negCos volume a b := fun a b =>
      continuous_negCos.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) χ),
      hzero 0 (π / 2) le_rfl le_rfl (by linarith [pi_pos])]
    rw [integral_congr_Ioo hχ (k := fun t => -cos t) fun t ht => by
      have hc : cos t ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le ht.1.le (by linarith [ht.2, pi_pos])
      unfold negCos
      exact max_eq_left (by linarith)]
    simp only [intervalIntegral.integral_neg, integral_cos, sin_pi_div_two, zero_add]
    have hc := one_sub_sq_div_two_le_cos (x := χ - π / 2)
    rw [cos_sub_pi_div_two] at hc
    rw [max_eq_left (by linarith)]
    linarith

namespace BalancedDatum

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {S : Set ℝ} (D : BalancedDatum θ f f' φ ψ S)
include D

set_option linter.unusedSectionVars false

/-- `E_D(b) - E_D(a) = ∫_a^b (1 - ρ_β) u_t dt`. -/
theorem ED_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ θ) :
    ED1 θ f b - ED1 θ f a = ∫ r in a..b, (1 - rhoB θ φ ψ f r) * cos r ∧
      ED2 θ f b - ED2 θ f a = ∫ r in a..b, (1 - rhoB θ φ ψ f r) * sin r := by
  have ma : a ∈ Icc 0 θ := ⟨ha, hab.trans hb⟩
  have mb : b ∈ Icc 0 θ := ⟨ha.trans hab, hb⟩
  have h1 := D.Cb_diff ha hab hb 1 0
  have h2 := D.Cb_diff ha hab hb 0 1
  simp only [mul_one, mul_zero, sub_zero, zero_sub] at h1 h2
  have i1 := D.intervalIntegrable_rhoB_mul' (w := fun r => -cos r) (by fun_prop) ma mb
  have i2 := D.intervalIntegrable_rhoB_mul' (w := fun r => -sin r) (by fun_prop) ma mb
  have e1 : ∫ r in a..b, (1 - rhoB θ φ ψ f r) * cos r =
      (∫ r in a..b, cos r) + ∫ r in a..b, rhoB θ φ ψ f r * -cos r := by
    rw [← intervalIntegral.integral_add (continuous_cos.intervalIntegrable _ _) i1]
    exact intervalIntegral.integral_congr fun r _ => by ring
  have e2 : ∫ r in a..b, (1 - rhoB θ φ ψ f r) * sin r =
      (∫ r in a..b, sin r) + ∫ r in a..b, rhoB θ φ ψ f r * -sin r := by
    rw [← intervalIntegral.integral_add (continuous_sin.intervalIntegrable _ _) i2]
    exact intervalIntegral.integral_congr fun r _ => by ring
  have e1' : ∫ r in a..b, rhoB θ φ ψ f r * -cos r = ∫ r in a..b, rhoB θ φ ψ f r * (-cos r) :=
    rfl
  rw [e1, e2, integral_cos, integral_sin]
  simp only [mul_neg] at h1 h2 ⊢
  simp only [ED1, ED2]
  constructor <;> linarith

/-- `q(b) - q(a) = -∫_a^b (G u_{t-θ}... )`, in coordinates. -/
theorem Q_diff (a b : ℝ) :
    Q1 θ f b - Q1 θ f a = ∫ r in a..b, (Ga θ f r * -cos (θ - r) + Fa θ f r * -cos r) ∧
      Q2 θ f b - Q2 θ f a = ∫ r in a..b, (Ga θ f r * sin (θ - r) + Fa θ f r * -sin r) := by
  have hF := continuous_Fa (θ := θ) D.hf
  have hG := continuous_Ga (θ := θ) D.hf
  obtain ⟨h1, h2, -⟩ := lemma_13_2_4_b D.hs D.hf 0
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (lemma_13_2_4_b D.hs D.hf x).1) (by apply Continuous.intervalIntegrable; fun_prop)]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (lemma_13_2_4_b D.hs D.hf x).2.1) (by apply Continuous.intervalIntegrable; fun_prop)]

end BalancedDatum


/-- The hypotheses of Lemma 13.3.6, with `m = θ/2`, `χ = θ - φ`. -/
structure RectHyp (θ : ℝ) (f : ℝ → ℝ) (φ ψ C : ℝ) : Prop where
  /-- `F, G > 0` in the open core. -/
  hFG : ∀ t ∈ Ioo φ (θ - φ), 0 < Fa θ f t ∧ 0 < Ga θ f t
  /-- `G ≥ F` on `[φ, m]`. -/
  hGF : ∀ t ∈ Icc φ (θ / 2), Fa θ f t ≤ Ga θ f t
  /-- `F(m) < 1`. -/
  hFm : Fa θ f (θ / 2) < 1
  /-- `1/2 ≤ ρ_β < 1` a.e. on `[0, max(ψ, m)]`. -/
  hρ : ∀ᵐ t, t ∈ Ioo 0 (max ψ (θ / 2)) → 1 / 2 ≤ rhoB θ φ ψ f t ∧ rhoB θ φ ψ f t < 1
  /-- `ρ_β ≤ C` a.e. on `[0, χ]`. -/
  hC : ∀ᵐ t, t ∈ Ioo 0 (θ - φ) → rhoB θ φ ψ f t ≤ C
  /-- The width condition (13.5). -/
  hw : C * max (θ - φ - π / 2) 0 ^ 2 < sin φ

namespace BalancedDatum

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ C : ℝ} {S : Set ℝ} (D : BalancedDatum θ f f' φ ψ S)
  (H : RectHyp θ f φ ψ C)
include D

set_option linter.unusedSectionVars false

theorem m_lt_pi_div_two : θ / 2 < π / 2 := by linarith [D.hθπ]
theorem φ_lt_m : φ < θ / 2 := D.hφθ
theorem m_lt_χ : θ / 2 < θ - φ := by linarith [D.hφθ]
theorem ψ_le_χ : ψ ≤ θ - φ := D.hψ
theorem M_le_χ : max ψ (θ / 2) ≤ θ - φ := max_le D.hψ D.m_lt_χ.le
theorem χ_lt_pi : θ - φ < π := by linarith [D.hθπ, D.hφ]
theorem χ_le_θ : θ - φ ≤ θ := by linarith [D.hφ]
theorem sin_θ_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi D.hθ D.hθπ

include H

theorem rect_F_nonneg {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) : 0 ≤ Fa θ f t := by
  have hc := continuous_Fa (θ := θ) D.hf
  have hsub : closure (Ioo φ (θ - φ)) ⊆ {t | 0 ≤ Fa θ f t} :=
    (isClosed_le continuous_const hc).closure_subset_iff.2 fun t ht => (H.hFG t ht).1.le
  rw [closure_Ioo (by linarith [D.hφθ])] at hsub
  exact hsub ht

theorem rect_G_nonneg {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) : 0 ≤ Ga θ f t := by
  have hc := continuous_Ga (θ := θ) D.hf
  have hsub : closure (Ioo φ (θ - φ)) ⊆ {t | 0 ≤ Ga θ f t} :=
    (isClosed_le continuous_const hc).closure_subset_iff.2 fun t ht => (H.hFG t ht).2.le
  rw [closure_Ioo (by linarith [D.hφθ])] at hsub
  exact hsub ht

theorem rect_ED2_le {t : ℝ} (ht : t ∈ Icc 0 (max ψ (θ / 2))) :
    ED2 θ f t ≤ (1 - cos t) / 2 := by
  obtain ⟨-, -, -, -, -, ⟨-, hE0⟩, -⟩ := D.lemma_13_3_2
  have htθ : t ≤ θ := ht.2.trans (D.M_le_χ.trans D.χ_le_θ)
  have h := (D.ED_diff le_rfl ht.1 htθ).2
  rw [hE0, sub_zero] at h
  have hle : ∫ r in (0 : ℝ)..t, (1 - rhoB θ φ ψ f r) * sin r ≤ ∫ r in (0 : ℝ)..t, 1 / 2 * sin r := by
    refine integral_mono_Ioo ht.1
      (D.intervalIntegrable_one_sub_rhoB_mul continuous_sin ⟨le_rfl, D.hθ.le⟩ ⟨ht.1, htθ⟩)
      (by apply Continuous.intervalIntegrable; fun_prop) ?_
    filter_upwards [ae_Ioo_mono H.hρ le_rfl ht.2] with r hr hrm
    have hs : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hrm.1.le
      (by linarith [hrm.2, D.hθπ])
    nlinarith [(hr hrm).1]
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero] at hle
  linarith

theorem rect_ED2_strictMonoOn : StrictMonoOn (ED2 θ f) (Icc 0 (max ψ (θ / 2))) := by
  intro a ha b hb hab
  have hbθ : b ≤ θ := hb.2.trans (D.M_le_χ.trans D.χ_le_θ)
  have h := (D.ED_diff ha.1 hab.le hbθ).2
  have hpos : 0 < ∫ r in a..b, (1 - rhoB θ φ ψ f r) * sin r := by
    refine integral_pos_Ioo hab
      (D.intervalIntegrable_one_sub_rhoB_mul continuous_sin ⟨ha.1, hab.le.trans hbθ⟩
        ⟨ha.1.trans hab.le, hbθ⟩) ?_
    filter_upwards [ae_Ioo_mono H.hρ ha.1 hb.2] with r hr hrm
    have hs : 0 < sin r := sin_pos_of_pos_of_lt_pi (ha.1.trans_lt hrm.1)
      (by linarith [hrm.2, D.hθπ])
    have := (hr hrm).2
    nlinarith
  linarith

/-- `E_D₁` increases on `[a, b] ⊆ [0, min(max(ψ, m), π/2)]`. -/
theorem rect_ED1_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ max ψ (θ / 2))
    (hb' : b ≤ π / 2) : ED1 θ f a ≤ ED1 θ f b := by
  have hbθ : b ≤ θ := hb.trans (D.M_le_χ.trans D.χ_le_θ)
  have h := (D.ED_diff ha hab hbθ).1
  have hnn : 0 ≤ ∫ r in a..b, (1 - rhoB θ φ ψ f r) * cos r := by
    refine integral_nonneg_Ioo hab ?_
    filter_upwards [ae_Ioo_mono H.hρ ha hb] with r hr hrm
    have hc : 0 ≤ cos r := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hrm.1, pi_pos])
      (by linarith [hrm.2])
    have := (hr hrm).2
    nlinarith
  linarith

/-- `E_D₁` decreases on `[a, b] ⊆ [π/2, max(ψ, m)]`. -/
theorem rect_ED1_anti {a b : ℝ} (ha : π / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ max ψ (θ / 2)) :
    ED1 θ f b ≤ ED1 θ f a := by
  have hbθ : b ≤ θ := hb.trans (D.M_le_χ.trans D.χ_le_θ)
  have h := (D.ED_diff (a := a) (b := b) (by linarith [pi_pos]) hab hbθ).1
  have hnn : ∫ r in a..b, (1 - rhoB θ φ ψ f r) * cos r ≤ 0 := by
    have := integral_nonneg_Ioo (g := fun r => -((1 - rhoB θ φ ψ f r) * cos r)) hab (by
      filter_upwards [ae_Ioo_mono (a' := a) (b' := b) H.hρ (by linarith [pi_pos]) hb] with r hr hrm
      have hc : cos r ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith [hrm.1])
        (by linarith [hrm.2, hb, D.M_le_χ, D.χ_lt_pi, pi_pos])
      have := (hr hrm).2
      nlinarith)
    rw [intervalIntegral.integral_neg] at this
    linarith
  linarith

theorem rect_ED1_phaseI {t : ℝ} (ht : t ∈ Icc 0 φ) : ED1 θ f t - ED1 θ f 0 = sin t / 2 := by
  have htθ : t ≤ θ := ht.2.trans (by linarith [D.hφθ, D.hφ])
  rw [(D.ED_diff le_rfl ht.1 htθ).1, integral_congr_Ioo ht.1 (k := fun r => 1 / 2 * cos r)
    fun r hr => by rw [D.rhoB_I (hr.2.trans_le ht.2)]; ring]
  rw [intervalIntegral.integral_const_mul, integral_cos, sin_zero]
  ring

/-- The total loss `L = ∫_0^χ ρ_β (-cos t)₊ dt` is less than the gain `½ sin φ`. -/
theorem rect_loss_lt :
    ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * negCos t < sin φ / 2 := by
  have hχ0 : 0 ≤ θ - φ := by linarith [D.hφθ, D.hφ]
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi D.hφ (by linarith [D.hφθ, D.hθπ, D.hθ, pi_pos])
  have hle : ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * negCos t ≤
      ∫ t in (0 : ℝ)..(θ - φ), C * negCos t := by
    refine integral_mono_Ioo hχ0
      (D.intervalIntegrable_rhoB_mul' continuous_negCos ⟨le_rfl, D.hθ.le⟩ ⟨hχ0, D.χ_le_θ⟩)
      (by apply Continuous.intervalIntegrable; exact continuous_const.mul continuous_negCos) ?_
    filter_upwards [H.hC] with r hr hrm
    exact mul_le_mul_of_nonneg_right (hr hrm) (negCos_nonneg r)
  rw [intervalIntegral.integral_const_mul] at hle
  have hI := integral_negCos_le hχ0 D.χ_lt_pi.le
  have hI0 : 0 ≤ ∫ t in (0 : ℝ)..(θ - φ), negCos t :=
    intervalIntegral.integral_nonneg hχ0 fun t _ => negCos_nonneg t
  have hw := H.hw
  rcases le_total 0 C with hC | hC
  · have := mul_le_mul_of_nonneg_left hI hC
    linarith
  · have := mul_nonpos_of_nonpos_of_nonneg hC hI0
    linarith

/-- The tail loss `P = ∫_φ^ψ (1 - ρ_β)(-cos)₊` and the core loss `∫_x^χ F (-cos)₊` together
are at most `L`, by the balance identity. -/
theorem rect_losses_le {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) :
    (∫ t in φ..ψ, (1 - rhoB θ φ ψ f t) * negCos t) + (∫ t in x..(θ - φ), Fa θ f t * negCos t) ≤
      ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * negCos t := by
  have hF := continuous_Fa (θ := θ) D.hf
  have m0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, D.hθ.le⟩
  have mφ : φ ∈ Icc 0 θ := ⟨D.hφ.le, by linarith [D.hφθ, D.hφ]⟩
  have mψ : ψ ∈ Icc 0 θ := ⟨D.hφ.le.trans D.hφψ.le, D.hψ.trans D.χ_le_θ⟩
  have hFw : Continuous fun t => Fa θ f t * negCos t := hF.mul continuous_negCos
  rw [D.balance continuous_negCos,
    ← intervalIntegral.integral_add_adjacent_intervals
      (D.intervalIntegrable_one_sub_rhoB_mul continuous_negCos m0 mφ)
      (D.intervalIntegrable_one_sub_rhoB_mul continuous_negCos mφ mψ),
    ← intervalIntegral.integral_add_adjacent_intervals (hFw.intervalIntegrable φ x)
      (hFw.intervalIntegrable x (θ - φ))]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..φ, (1 - rhoB θ φ ψ f t) * negCos t := by
    refine integral_nonneg_Ioo D.hφ.le (Eventually.of_forall fun r hr => ?_)
    rw [D.rhoB_I hr.2]
    exact mul_nonneg (by norm_num) (negCos_nonneg r)
  have h2 : 0 ≤ ∫ t in φ..x, Fa θ f t * negCos t := by
    refine integral_nonneg_Ioo hx.1 (Eventually.of_forall fun r hr => ?_)
    exact mul_nonneg (H.hFG r ⟨hr.1, hr.2.trans_le hx.2⟩).1.le (negCos_nonneg r)
  linarith

/-- The tail keeps a positive part of its initial gain: `E_D(t)₁ - E_D(0)₁ ≥ ½ sin φ - P`
for `φ ≤ t ≤ ψ`. -/
theorem rect_tail_gain {t : ℝ} (ht : t ∈ Icc φ ψ) :
    sin φ / 2 - ∫ r in φ..ψ, (1 - rhoB θ φ ψ f r) * negCos r ≤ ED1 θ f t - ED1 θ f 0 := by
  have mφ : φ ∈ Icc 0 θ := ⟨D.hφ.le, by linarith [D.hφθ, D.hφ]⟩
  have hψθ : ψ ≤ θ := D.hψ.trans D.χ_le_θ
  have mt : t ∈ Icc 0 θ := ⟨D.hφ.le.trans ht.1, ht.2.trans hψθ⟩
  have mψ : ψ ∈ Icc 0 θ := ⟨D.hφ.le.trans D.hφψ.le, hψθ⟩
  have hψM : ψ ≤ max ψ (θ / 2) := le_max_left _ _
  have h1 := D.rect_ED1_phaseI H ⟨D.hφ.le, le_rfl⟩
  have h2 := (D.ED_diff D.hφ.le ht.1 mt.2).1
  have h3 : -∫ r in φ..t, (1 - rhoB θ φ ψ f r) * negCos r ≤
      ∫ r in φ..t, (1 - rhoB θ φ ψ f r) * cos r := by
    rw [← intervalIntegral.integral_neg]
    refine integral_mono_Ioo ht.1
      (D.intervalIntegrable_one_sub_rhoB_mul continuous_negCos mφ mt).neg
      (D.intervalIntegrable_one_sub_rhoB_mul continuous_cos mφ mt) ?_
    filter_upwards [ae_Ioo_mono H.hρ D.hφ.le (ht.2.trans hψM)] with r hr hrm
    have := (hr hrm).2
    have := neg_negCos_le_cos r
    nlinarith
  have h4 : ∫ r in φ..t, (1 - rhoB θ φ ψ f r) * negCos r ≤
      ∫ r in φ..ψ, (1 - rhoB θ φ ψ f r) * negCos r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (D.intervalIntegrable_one_sub_rhoB_mul continuous_negCos mφ mt)
      (D.intervalIntegrable_one_sub_rhoB_mul continuous_negCos mt mψ)]
    have : 0 ≤ ∫ r in t..ψ, (1 - rhoB θ φ ψ f r) * negCos r := by
      refine integral_nonneg_Ioo ht.2 ?_
      filter_upwards [ae_Ioo_mono H.hρ mt.1 hψM] with r hr hrm
      exact mul_nonneg (by linarith [(hr hrm).2]) (negCos_nonneg r)
    linarith
  have e : ED1 θ f t - ED1 θ f 0 = (ED1 θ f t - ED1 θ f φ) + (ED1 θ f φ - ED1 θ f 0) := by ring
  rw [e, h2, h1]
  linarith

/-- The tail stays right of its starting point: `E_D(t)₁ > E_D(0)₁` for `0 < t ≤ ψ`. -/
theorem rect_tail_left {t : ℝ} (ht : t ∈ Ioc 0 ψ) : ED1 θ f 0 < ED1 θ f t := by
  rcases le_total t φ with h | h
  · have := D.rect_ED1_phaseI H ⟨ht.1.le, h⟩
    have : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [D.hφθ, D.hθπ, D.hθ, pi_pos])
    linarith
  · have h1 := D.rect_tail_gain H ⟨h, ht.2⟩
    have h2 := D.rect_losses_le H (x := θ - φ) ⟨by linarith [D.hφθ], le_rfl⟩
    have h3 := D.rect_loss_lt H
    simp only [intervalIntegral.integral_same, add_zero] at h2
    linarith

/-- The right half of the core stays right of `E_D(0)`. -/
theorem rect_core_right {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) : ED1 θ f 0 < Q1 θ f x := by
  have hn := continuous_negCos
  have hF := continuous_Fa (θ := θ) D.hf
  have hG := continuous_Ga (θ := θ) D.hf
  have hxφ : φ ≤ x := D.hφθ.le.trans hx.1
  have hQ := (D.Q_diff x (θ - φ)).1
  rw [← D.junction1] at hQ
  have hge : -∫ r in x..(θ - φ), Fa θ f r * negCos r ≤
      -∫ r in x..(θ - φ), (Ga θ f r * -cos (θ - r) + Fa θ f r * -cos r) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
    refine integral_mono_Ioo hx.2
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) (Eventually.of_forall fun r hr => ?_)
    have hcore : r ∈ Ioo φ (θ - φ) := ⟨hxφ.trans_lt hr.1, hr.2⟩
    have hFr := (H.hFG r hcore).1
    have hGr := (H.hFG r hcore).2
    have hc : 0 ≤ cos (θ - r) := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [hr.2, D.hφ, pi_pos]) (by linarith [hr.1, hx.1, D.m_lt_pi_div_two])
    have := neg_negCos_le_cos r
    nlinarith [mul_nonneg hGr.le hc]
  have h1 := D.rect_tail_gain H ⟨D.hφψ.le, le_rfl⟩
  have h2 := D.rect_losses_le H ⟨hxφ, hx.2⟩
  have h3 := D.rect_loss_lt H
  linarith

/-- The left half of the core stays right of `E_D(0)`. -/
theorem rect_core_left {x : ℝ} (hx : x ∈ Icc φ (θ / 2)) : ED1 θ f 0 < Q1 θ f x := by
  have hxM : x ≤ max ψ (θ / 2) := hx.2.trans (le_max_right _ _)
  have hx2 : x ≤ π / 2 := hx.2.trans D.m_lt_pi_div_two.le
  have h1 := D.rect_ED1_mono H D.hφ.le hx.1 hxM hx2
  have h2 := D.rect_ED1_phaseI H ⟨D.hφ.le, le_rfl⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi D.hφ (by linarith [D.hφθ, D.hθπ, D.hθ, pi_pos])
  have hE := ((lemma_13_2_4_c D.hs D.hf).2.1 x).1
  have hG := D.rect_G_nonneg H ⟨hx.1, hx.2.trans D.m_lt_χ.le⟩
  have hc : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [D.hφ, hx.1, pi_pos]) hx2
  have hs := D.sin_θ_pos
  have : 0 ≤ sin θ * Ga θ f x * cos x := mul_nonneg (mul_nonneg hs.le hG) hc
  nlinarith

/-- The core is above the floor and below the ceiling on its left half. -/
theorem rect_core_height {x : ℝ} (hx : x ∈ Icc φ (θ / 2)) : 0 < Q2 θ f x ∧ Q2 θ f x < 1 := by
  obtain ⟨-, -, -, -, -, ⟨-, hE0⟩, -⟩ := D.lemma_13_3_2
  have hF := continuous_Fa (θ := θ) D.hf
  have hG := continuous_Ga (θ := θ) D.hf
  have hs := D.sin_θ_pos
  have hm2 := D.m_lt_pi_div_two
  have hxM : x ∈ Icc 0 (max ψ (θ / 2)) := ⟨D.hφ.le.trans hx.1, hx.2.trans (le_max_right _ _)⟩
  have hmM : θ / 2 ∈ Icc 0 (max ψ (θ / 2)) := ⟨by linarith [D.hθ], le_max_right _ _⟩
  have hx0 : 0 < x := D.hφ.trans_le hx.1
  have hE2x : 0 < ED2 θ f x := by
    have := D.rect_ED2_strictMonoOn H ⟨le_rfl, le_max_of_le_right (by linarith [D.hθ])⟩ hxM hx0
    rwa [hE0] at this
  have hEx := ((lemma_13_2_4_c D.hs D.hf).2.1 x).2
  have hGx := D.rect_G_nonneg H ⟨hx.1, hx.2.trans D.m_lt_χ.le⟩
  have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith [hx.2])
  refine ⟨by nlinarith [mul_nonneg (mul_nonneg hs.le hGx) hsx], ?_⟩
  -- `q₂` increases on `[x, m]`
  have hmono : Q2 θ f x ≤ Q2 θ f (θ / 2) := by
    have h := (D.Q_diff x (θ / 2)).2
    have : 0 ≤ ∫ r in x..(θ / 2), (Ga θ f r * sin (θ - r) + Fa θ f r * -sin r) := by
      refine integral_nonneg_Ioo hx.2 (Eventually.of_forall fun r hr => ?_)
      have hcore : r ∈ Ioo φ (θ - φ) := ⟨hx.1.trans_lt hr.1, hr.2.trans D.m_lt_χ⟩
      have hFr := (H.hFG r hcore).1
      have hGF := H.hGF r ⟨hcore.1.le, hr.2.le⟩
      have hsr : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1])
        (by linarith [hr.2, pi_pos])
      have hsub : sin r ≤ sin (θ - r) := by
        have e := sin_sub_sin (θ - r) r
        have h1 : 0 ≤ sin ((θ - r - r) / 2) := sin_nonneg_of_nonneg_of_le_pi
          (by linarith [hr.2]) (by linarith [hr.1, D.hθπ, hx0, pi_pos])
        have h2 : 0 ≤ cos ((θ - r + r) / 2) := by
          rw [show (θ - r + r) / 2 = θ / 2 by ring]
          exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [D.hθ, pi_pos]) hm2.le
        nlinarith [mul_nonneg h1 h2]
      nlinarith [mul_le_mul_of_nonneg_right hGF (hsr.trans hsub), mul_le_mul_of_nonneg_left hsub hFr.le]
    linarith
  -- the value at `m`
  have hEm := ((lemma_13_2_4_c D.hs D.hf).2.1 (θ / 2)).2
  have hE2m := D.rect_ED2_le H hmM
  have hGm : Ga θ f (θ / 2) = Fa θ f (θ / 2) := by
    rw [Ga_eq]; congr 1; ring
  have hGm1 : Ga θ f (θ / 2) < 1 := hGm ▸ H.hFm
  have hsm : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [D.hθ])
    (by linarith [pi_pos])
  have hcm : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [D.hθ, pi_pos], hm2⟩
  have hs2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have hsq := sin_sq_add_cos_sq (θ / 2)
  have hlt : sin θ * Ga θ f (θ / 2) * sin (θ / 2) < sin θ * sin (θ / 2) := by
    have := mul_lt_mul_of_pos_left hGm1 (mul_pos hs hsm)
    nlinarith
  have hkey : (1 - cos (θ / 2)) / 2 + sin θ * sin (θ / 2) ≤ 1 := by
    rw [hs2]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ cos (θ / 2) + 1)
      (sq_nonneg (2 * cos (θ / 2) - 1))]
  have : Q2 θ f (θ / 2) < 1 := by nlinarith
  linarith

/-- The `D`-tail stays left of the axis `x = x₀`. -/
theorem rect_tail_right {t : ℝ} (ht : t ∈ Icc 0 ψ) : ED1 θ f t < Q1 θ f (θ / 2) := by
  have hF := continuous_Fa (θ := θ) D.hf
  have hG := continuous_Ga (θ := θ) D.hf
  have hs := D.sin_θ_pos
  have hm2 := D.m_lt_pi_div_two
  have hmcore : θ / 2 ∈ Ioo φ (θ - φ) := ⟨D.hφθ, D.m_lt_χ⟩
  have hψM : ψ ≤ max ψ (θ / 2) := le_max_left _ _
  rcases le_or_gt ψ (θ / 2) with hψm | hψm
  · have h1 := D.rect_ED1_mono H ht.1 (ht.2.trans hψm) (le_max_right _ _) hm2.le
    have hE := ((lemma_13_2_4_c D.hs D.hf).2.1 (θ / 2)).1
    have hGm := (H.hFG _ hmcore).2
    have hcm : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [D.hθ, pi_pos], hm2⟩
    have : 0 < sin θ * Ga θ f (θ / 2) * cos (θ / 2) := by positivity
    nlinarith
  · set ts := min ψ (π / 2) with hts
    have hts_le : ts ≤ ψ := min_le_left _ _
    have hts_le' : ts ≤ π / 2 := min_le_right _ _
    have hmts : θ / 2 < ts := lt_min hψm hm2
    -- `E_D(t)₁ ≤ E_D(t*)₁`
    have h1 : ED1 θ f t ≤ ED1 θ f ts := by
      rcases le_total t (π / 2) with h | h
      · exact D.rect_ED1_mono H ht.1 (le_min ht.2 h) (hts_le.trans hψM) hts_le'
      · have hts' : ts = π / 2 := min_eq_right (h.trans ht.2)
        rw [hts']
        exact D.rect_ED1_anti H le_rfl h (ht.2.trans hψM)
    have htscore : ts ∈ Icc φ (θ - φ) := ⟨(D.hφθ.trans hmts).le, hts_le.trans D.hψ⟩
    have hE := ((lemma_13_2_4_c D.hs D.hf).2.1 ts).1
    have hGts := D.rect_G_nonneg H htscore
    have hcts : 0 ≤ cos ts := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [D.hθ, pi_pos]) hts_le'
    have h2 : ED1 θ f ts ≤ Q1 θ f ts := by
      have : 0 ≤ sin θ * Ga θ f ts * cos ts := by positivity
      nlinarith
    have h3 : Q1 θ f ts < Q1 θ f (θ / 2) := by
      have h := (D.Q_diff (θ / 2) ts).1
      have : 0 < ∫ r in (θ / 2)..ts, -(Ga θ f r * -cos (θ - r) + Fa θ f r * -cos r) := by
        refine integral_pos_Ioo hmts (by apply Continuous.intervalIntegrable; fun_prop)
          (Eventually.of_forall fun r hr => ?_)
        have hcore : r ∈ Ioo φ (θ - φ) :=
          ⟨D.hφθ.trans hr.1, hr.2.trans_le (hts_le.trans D.hψ)⟩
        have hFr := (H.hFG r hcore).1
        have hGr := (H.hFG r hcore).2
        have hc1 : 0 < cos (θ - r) := cos_pos_of_mem_Ioo
          ⟨by linarith [hcore.2, D.hφ, pi_pos], by linarith [hr.1]⟩
        have hc2 : 0 ≤ cos r := cos_nonneg_of_neg_pi_div_two_le_of_le
          (by linarith [D.hθ, hr.1, pi_pos]) (hr.2.le.trans hts_le')
        nlinarith [mul_pos hGr hc1, mul_nonneg hFr.le hc2]
      rw [intervalIntegral.integral_neg] at this
      linarith
    linarith


omit H in
/-- **Lemma 13.3.6 (A common rectangle for the core and tails).** Let a balanced datum have
`χ = θ - φ` and `m = θ/2`. Suppose that `F, G > 0` in the open core, `G ≥ F` on `[φ, m]`,
`F(m) < 1`, and `1/2 ≤ ρ_β < 1` a.e. on `[0, max(ψ, m)]`. If `ρ_β ≤ C` a.e. on `[0, χ]` and
`sin φ > C (χ - π/2)₊²`, then `ℓ > 0` and the core lies in `(x₀ - ℓ, x₀ + ℓ) × (0, 1)`. The
`D`-tail rises strictly from `E_D(0)` and thereafter lies in `(x₀ - ℓ, x₀) × (0, 1)`. The
`B`-tail is its reflection. -/
theorem lemma_13_3_6 {C : ℝ}
    (hFG : ∀ t ∈ Ioo φ (θ - φ), 0 < Fa θ f t ∧ 0 < Ga θ f t)
    (hGF : ∀ t ∈ Icc φ (θ / 2), Fa θ f t ≤ Ga θ f t) (hFm : Fa θ f (θ / 2) < 1)
    (hρ : ∀ᵐ t, t ∈ Ioo 0 (max ψ (θ / 2)) → 1 / 2 ≤ rhoB θ φ ψ f t ∧ rhoB θ φ ψ f t < 1)
    (hC : ∀ᵐ t, t ∈ Ioo 0 (θ - φ) → rhoB θ φ ψ f t ≤ C)
    (hw : C * max (θ - φ - π / 2) 0 ^ 2 < sin φ) :
    let x₀ := Q1 θ f (θ / 2)
    let ℓ := ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t
    0 < ℓ ∧
      (∀ t ∈ Icc φ (θ - φ), Q1 θ f t ∈ Ioo (x₀ - ℓ) (x₀ + ℓ) ∧ Q2 θ f t ∈ Ioo 0 1) ∧
      StrictMonoOn (ED2 θ f) (Icc 0 ψ) ∧
      (∀ t ∈ Ioc 0 ψ, ED1 θ f t ∈ Ioo (x₀ - ℓ) x₀ ∧ ED2 θ f t ∈ Ioo 0 1) ∧
      (∀ t, EB1 θ f (θ - t) = 2 * x₀ - ED1 θ f t ∧ EB2 θ f (θ - t) = ED2 θ f t) := by
  intro x₀ ℓ
  have H : RectHyp θ f φ ψ C := ⟨hFG, hGF, hFm, hρ, hC, hw⟩
  obtain ⟨hl, -, -, -, -, ⟨-, hE0⟩, -⟩ := D.lemma_13_3_2
  have hl' : ℓ = x₀ - ED1 θ f 0 := hl
  have hm : θ / 2 ∈ Icc φ (θ / 2) := ⟨D.hφθ.le, le_rfl⟩
  have hℓ : 0 < ℓ := by have := D.rect_core_left H hm; rw [hl']; linarith
  have hsym := (lemma_13_2_4_e D.hs D.hf).2.1
  have hcore_lo : ∀ t ∈ Icc φ (θ - φ), x₀ - ℓ < Q1 θ f t := fun t ht => by
    rw [hl', sub_sub_cancel]
    rcases le_total t (θ / 2) with h | h
    · exact D.rect_core_left H ⟨ht.1, h⟩
    · exact D.rect_core_right H ⟨h, ht.2⟩
  refine ⟨hℓ, fun t ht => ⟨⟨hcore_lo t ht, ?_⟩, ?_⟩, ?_, fun t ht => ⟨⟨?_, ?_⟩, ?_⟩, fun t => ?_⟩
  · have ht' : θ - t ∈ Icc φ (θ - φ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := hcore_lo _ ht'
    have h2 := (hsym t).1
    show Q1 θ f t < x₀ + ℓ
    linarith
  · rcases le_total t (θ / 2) with h | h
    · exact D.rect_core_height H ⟨ht.1, h⟩
    · have ht' : θ - t ∈ Icc φ (θ / 2) := ⟨by linarith [ht.2], by linarith⟩
      rw [(hsym t).2]
      exact D.rect_core_height H ht'
  · exact (D.rect_ED2_strictMonoOn H).mono (Icc_subset_Icc le_rfl (le_max_left _ _))
  · rw [hl', sub_sub_cancel]; exact D.rect_tail_left H ht
  · exact D.rect_tail_right H ⟨ht.1.le, ht.2⟩
  · have htM : t ∈ Icc 0 (max ψ (θ / 2)) := ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
    have h1 := D.rect_ED2_strictMonoOn H ⟨le_rfl, htM.1.trans htM.2⟩ htM ht.1
    rw [hE0] at h1
    have h2 := D.rect_ED2_le H htM
    have h3 : -1 < cos t := by
      have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1
        (by linarith [ht.2, D.hψ, D.χ_lt_pi])
      have hc := cos_le_one t
      nlinarith [sin_sq_add_cos_sq t, neg_one_le_cos t]
    exact ⟨h1, by linarith⟩
  · have h := ((lemma_13_2_4_e D.hs D.hf).2.2.2.2.1 t)
    exact ⟨by linarith [h.1], h.2.symm⟩

end BalancedDatum

end Ch13

end AngledSofa
