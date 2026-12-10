import SofaProof.FiveSofa.OClearance

/-!
# The niche boundary of a five-phase datum for `0 < θ ≤ 2π/3` (Theorem 13.5.4)

Under `OSetup θ φ ψ f` and the hypotheses of Theorem 13.5.4 that are not yet part of
`OSetup`, we prove every field of `SigmaData θ f φ ψ a b` with
`a = E_D(0)₁ = x₀ - ℓ` and `b = M - a = x₀ + ℓ`, the ends of the top edge of the cap. These are
the "Signs and clearance", "Phase I", "The common rectangle" and "Simplicity (N1)" steps of the
proof of Theorem 13.5.4, together with Lemma 13.3.3 (the rectangle in the cap) and Lemma 13.3.6
(the common rectangle for the core and tails).

The extra hypotheses (see `OSetup.sigmaData`) are:

* `3 θ ≤ 2 π`;
* phase I (Lemma 13.4.1 with (P3)): `F ≤ F(φ)`, `(G(φ) - 1) sin (ψ + x) ≤ s G(x)` and `F < G`
  on `[0, φ]` (the last is the bound of Section 16.5, "The swept niche");
* `F(ψ) ≥ 1/2` and `F(θ/2) < 1` (the radius bound `1/2 ≤ ρ_β < 1` of Lemma 13.3.6 on
  `[0, max (ψ, θ/2)]`; for `ψ < θ/2` this is (P2));
* (P4): `sin φ > G(φ) (θ - φ - π/2)₊²`.

The rectangle in the cap is proved directly from the wall values, which needs `3 θ ≤ 2 π`
in place of the convexity argument of Lemma 13.3.3.  The width estimate follows Lemma 13.3.6,
with the loss bounded by `(-cos r)₊ ≤ (r - π/2)₊`.  The core stays on its side of the axis
by the strict form of Lemma 8.5.2 (ii) (`avalQ_gt`), as in "Simplicity (N1)".
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set MeasureTheory Filter Topology FivePhase

namespace OSetup

variable {θ φ ψ : ℝ} {f : ℝ → ℝ} (S : OSetup θ φ ψ f)
include S

set_option linter.unusedSectionVars false

theorem φ_lt_m : φ < θ / 2 := by linarith [S.φ_lt_θφ]
theorem m_lt_χ : θ / 2 < θ - φ := by linarith [S.φ_lt_θφ]
theorem m_lt : θ / 2 < π / 2 := by linarith [S.hπ]
theorem ψ_lt_θ : ψ < θ := by linarith [S.hψχ, S.hφ]
theorem ψ_pos : 0 < ψ := by linarith [S.hφψ, S.hφ]
theorem T_mem : θ - ψ ∈ Icc φ (θ - φ) := ⟨S.φ_lt_θψ.le, S.θψ_lt_θφ.le⟩

theorem Ga_T : Ga θ f (θ - ψ) = Fa θ f ψ := by rw [Ga_eq, sub_sub_cancel]

theorem Ga_m : Ga θ f (θ / 2) = Fa θ f (θ / 2) := by
  rw [Ga_eq, show θ - θ / 2 = θ / 2 by ring]

/-! ### The density -/

theorem rhoT_nonneg (r : ℝ) : 0 ≤ rhoT θ φ ψ f r := by
  unfold rhoT
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact (S.Ga_pos ⟨(not_le.mp h1).le, h2.trans S.θψ_lt_θφ.le⟩).le
  · have := S.Ga_pos ⟨(not_le.mp h1).le, h3⟩; linarith
  · norm_num

theorem rhoT_ge_half (hP2a : 1 / 2 ≤ Fa θ f ψ) {r : ℝ} (hr : min (θ - ψ) (θ / 2) ≤ r) :
    1 / 2 ≤ rhoT θ φ ψ f r := by
  have hmin : φ < min (θ - ψ) (θ / 2) := lt_min S.φ_lt_θψ S.φ_lt_m
  unfold rhoT
  split_ifs with h1 h2 h3
  · linarith
  · have := S.Ga_le ⟨by linarith, h2.trans S.θψ_lt_θφ.le⟩ S.T_mem h2
    rw [S.Ga_T] at this; linarith
  · have := S.Ga_pos ⟨by linarith, h3⟩; linarith
  · exact le_rfl

theorem rhoT_lt_one_of {r : ℝ} (hr : θ - ψ < r) : rhoT θ φ ψ f r < 1 := by
  rw [rhoT, if_neg (by linarith [S.φ_lt_θψ]), if_neg (not_le.mpr hr)]
  split_ifs with h
  · have := S.Ga_le S.T_mem ⟨by linarith [S.φ_lt_θψ], h⟩ hr.le
    linarith [S.Ga_T_lt_one]
  · norm_num

theorem rhoT_le_one' (hP2b : Fa θ f (θ / 2) < 1) {r : ℝ} (hr : min (θ - ψ) (θ / 2) ≤ r) :
    rhoT θ φ ψ f r ≤ 1 := by
  rcases lt_or_ge (θ - ψ) r with h | h
  · exact (S.rhoT_lt_one_of h).le
  have hmin : φ < min (θ - ψ) (θ / 2) := lt_min S.φ_lt_θψ S.φ_lt_m
  have hr' : r ∈ Icc φ (θ - φ) := ⟨by linarith, h.trans S.θψ_lt_θφ.le⟩
  rw [rhoT, if_neg (by linarith), if_pos h]
  rcases le_or_gt (θ / 2) r with h' | h'
  · have := S.Ga_le ⟨S.φ_lt_m.le, S.m_lt_χ.le⟩ hr' h'
    rw [S.Ga_m] at this; linarith
  · have e : r = θ - ψ := le_antisymm h (by
      rcases min_cases (θ - ψ) (θ / 2) with ⟨e1, -⟩ | ⟨e1, -⟩
      · linarith
      · linarith)
    rw [e]; exact S.Ga_T_lt_one.le

theorem rhoT_le_C (r : ℝ) : rhoT θ φ ψ f r ≤ Ga θ f φ := by
  have hG1 := S.one_lt_Ga_phi
  have hφm : φ ∈ Icc φ (θ - φ) := ⟨le_rfl, S.φ_lt_θφ.le⟩
  unfold rhoT
  split_ifs with h1 h2 h3
  · linarith
  · exact S.Ga_le hφm ⟨(not_le.mp h1).le, h2.trans S.θψ_lt_θφ.le⟩ (not_le.mp h1).le
  · have := S.Ga_le hφm ⟨(not_le.mp h1).le, h3⟩ (not_le.mp h1).le
    linarith
  · linarith

/-! ### The `D`-tail -/

/-- The times at which the `D`-tail has a corner. -/
def breaksD (θ φ ψ : ℝ) : Set ℝ := {x | θ - x ∈ breaks θ φ ψ}

theorem breaksD_countable : (breaksD θ φ ψ).Countable :=
  (breaks_countable θ φ ψ).preimage sub_right_injective

theorem hasDerivAt_ED2 {x : ℝ} (hx : x ∉ breaksD θ φ ψ) :
    HasDerivAt (ED2 θ f) ((1 - rhoT θ φ ψ f (θ - x)) * sin x) x := by
  have := S.ode (θ - x) hx
  rw [sub_sub_cancel] at this
  exact hasDerivAt_ED2_of S.hs.ne' S.hf this

theorem hasDerivAt_ED1 {x : ℝ} (hx : x ∉ breaksD θ φ ψ) :
    HasDerivAt (ED1 θ f) ((1 - rhoT θ φ ψ f (θ - x)) * cos x) x := by
  have := S.ode (θ - x) hx
  rw [sub_sub_cancel] at this
  exact hasDerivAt_ED1_of S.hs.ne' S.hf this

theorem not_breaksD {x : ℝ} (h1 : x ≠ θ - φ) (h2 : x ≠ ψ) (h3 : x ≠ φ) :
    x ∉ breaksD θ φ ψ := by
  simp only [breaksD, breaks, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨fun h => h1 (by linarith), fun h => h2 (by linarith), fun h => h3 (by linarith)⟩

theorem intervalIntegrable_one_sub_rhoT_sub_mul {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) :
    IntervalIntegrable (fun y => (1 - rhoT θ φ ψ f (θ - y)) * k y) volume a b := by
  have := (S.intervalIntegrable_one_sub_rhoT_mul (k := fun x => k (θ - x)) (by fun_prop)
    (θ - a) (θ - b)).comp_sub_left θ
  simp only [sub_sub_cancel] at this
  exact this

theorem ED1_le_of {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, 0 ≤ (1 - rhoT θ φ ψ f (θ - x)) * cos x) : ED1 θ f a ≤ ED1 θ f b :=
  le_of_deriv_off S.breaksD_countable (continuous_ED1 S.hf) (fun _ hx => S.hasDerivAt_ED1 hx)
    hab (S.intervalIntegrable_one_sub_rhoT_sub_mul continuous_cos a b) h

theorem ED1_ge_of {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, (1 - rhoT θ φ ψ f (θ - x)) * cos x ≤ 0) : ED1 θ f b ≤ ED1 θ f a := by
  have := le_of_deriv_off (h := fun x => -ED1 θ f x) S.breaksD_countable
    (continuous_ED1 S.hf).neg (fun x hx => (S.hasDerivAt_ED1 hx).neg) hab
    (S.intervalIntegrable_one_sub_rhoT_sub_mul continuous_cos a b).neg
    fun x hx => neg_nonneg.mpr (h x hx)
  linarith

theorem ED2_strictMonoOn : StrictMonoOn (ED2 θ f) (Icc 0 ψ) := by
  have hI : StrictMonoOn (ED2 θ f) (Icc 0 φ) := by
    refine strictMonoOn_Icc_of_deriv (continuous_ED2 S.hf).continuousOn
      (fun x hx => S.hasDerivAt_ED2 (not_breaksD S (by linarith [hx.2, S.φ_lt_θφ])
        (by linarith [hx.2, S.hφψ]) hx.2.ne)) fun x hx => ?_
    rw [S.rhoT_of_V (by linarith [hx.2])]
    have := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, S.φ_lt_m, S.m_lt, pi_pos])
    linarith
  have hII : StrictMonoOn (ED2 θ f) (Icc φ ψ) := by
    refine strictMonoOn_Icc_of_deriv (continuous_ED2 S.hf).continuousOn
      (fun x hx => S.hasDerivAt_ED2 (not_breaksD S (by linarith [hx.2, S.hψχ])
        hx.2.ne hx.1.ne')) fun x hx => ?_
    have := S.rhoT_lt_one_of (r := θ - x) (by linarith [hx.2])
    have := sin_pos_of_pos_of_lt_pi (x := x) (by linarith [hx.1, S.hφ]) (by linarith [hx.2, S.ψ_lt_θ, S.hπ])
    nlinarith
  exact StrictMonoOn.Icc_glue hI hII S.hφ.le S.hφψ.le

theorem ED2_deriv : HasDerivWithinAt (ED2 θ f) 0 (Ici 0) 0 := by
  have h := S.hasDerivAt_ED2 (x := 0) (not_breaksD S (by linarith [S.φ_lt_θφ, S.hφ])
    S.ψ_pos.ne (by linarith [S.hφ]))
  rw [sin_zero, mul_zero] at h
  exact h.hasDerivWithinAt

/-! ### Phase I -/

theorem Ga_pos_I (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x)
    {x : ℝ} (hx : x ∈ Icc 0 φ) : 0 < Ga θ f x := by
  have h1 := S.one_lt_Ga_phi
  have h2 : 0 < sin (ψ + x) := sin_pos_of_pos_of_lt_pi (by linarith [hx.1, S.ψ_pos])
    (by linarith [hx.2, S.hψχ, S.hπ])
  have := (mul_pos (by linarith : (0 : ℝ) < Ga θ f φ - 1) h2).trans_le (hG x hx)
  exact (mul_pos_iff_of_pos_left S.hs).mp this

theorem Ga_pos_tail (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x)
    {x : ℝ} (hx : x ∈ Icc 0 ψ) : 0 < Ga θ f x := by
  rcases le_total x φ with h | h
  · exact S.Ga_pos_I hG ⟨hx.1, h⟩
  · exact S.Ga_pos ⟨h, hx.2.trans S.hψχ.le⟩

theorem ED_below (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x) :
    ∀ x ∈ Ioo 0 ψ, ED2 θ f x < Q2 θ f x := by
  intro x hx
  have e := Q2_sub_ED2 (f := f) S.hs.ne' x
  have h1 := S.Ga_pos_tail hG (Ioo_subset_Icc_self hx)
  have h2 := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, S.ψ_lt_θ, S.hπ])
  have := mul_pos (mul_pos S.hs h1) h2
  linarith

theorem sin_lt_sin_sub {t : ℝ} (ht : t ∈ Ioo 0 (θ / 2)) : sin t < sin (θ - t) := by
  have e := sin_sub_sin (θ - t) t
  rw [show (θ - t - t) / 2 = θ / 2 - t by ring, show (θ - t + t) / 2 = θ / 2 by ring] at e
  have h1 := sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, S.hπ, S.h0] :
    θ / 2 - t < π)
  have h2 := cos_pos_of_mem_Ioo ⟨by linarith [S.h0, pi_pos], S.m_lt⟩
  nlinarith [mul_pos h1 h2]

theorem Q2_strictMonoOn (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x)
    (hFG : ∀ x ∈ Icc 0 φ, Fa θ f x < Ga θ f x) : StrictMonoOn (Q2 θ f) (Icc 0 (θ / 2)) := by
  refine strictMonoOn_Q2_of S.hs.ne' S.hf fun t ht => ?_
  have hlt := S.sin_lt_sin_sub ht
  have hs0 := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, S.m_lt, pi_pos])
  rcases le_total t φ with h | h
  · have hG0 := S.Ga_pos_I hG ⟨ht.1.le, h⟩
    have hFG' := hFG t ⟨ht.1.le, h⟩
    rcases le_total (Fa θ f t) 0 with hF | hF
    · nlinarith [mul_pos hG0 (hs0.trans hlt)]
    · nlinarith [mul_lt_mul_of_pos_right hFG' (hs0.trans hlt)]
  · have ht1 : t ∈ Icc φ (θ - φ) := ⟨h, by linarith [ht.2, S.m_lt_χ]⟩
    have ht2 : θ - t ∈ Icc φ (θ - φ) := ⟨by linarith [ht.2, S.φ_lt_m], by linarith⟩
    have hle := S.Fa_le ht1 ht2 (by linarith [ht.2])
    rw [← Ga_eq] at hle
    have hF0 := S.Fa_pos ht1
    nlinarith [mul_lt_mul_of_pos_left hlt hF0]

/-! ### Heights -/

theorem ED2_le_half (hP2a : 1 / 2 ≤ Fa θ f ψ) {y : ℝ} (hy : y ∈ Icc 0 (max ψ (θ / 2))) :
    ED2 θ f y ≤ (1 - cos y) / 2 := by
  have hmax : max ψ (θ / 2) < π := max_lt (by linarith [S.ψ_lt_θ, S.hπ]) (by linarith [S.hπ, S.h0])
  have := le_of_deriv_off (h := fun x => (1 - cos x) / 2 - ED2 θ f x)
    (h' := fun x => sin x / 2 - (1 - rhoT θ φ ψ f (θ - x)) * sin x) S.breaksD_countable
    (by have := continuous_ED2 (θ := θ) S.hf; fun_prop)
    (fun x hx => by
      have h := ((((hasDerivAt_cos x).const_sub 1).div_const 2)).sub (S.hasDerivAt_ED2 hx)
      refine h.congr_deriv ?_
      ring) hy.1
    ((Continuous.intervalIntegrable (by fun_prop) _ _).sub
      (S.intervalIntegrable_one_sub_rhoT_sub_mul continuous_sin _ _))
    fun x hx => by
      have h1 := S.rhoT_ge_half hP2a (r := θ - x) (by
        have := hx.2.trans hy.2
        rcases le_total ψ (θ / 2) with h | h
        · rw [max_eq_right h] at this; exact (min_le_right _ _).trans (by linarith)
        · rw [max_eq_left h] at this; exact (min_le_left _ _).trans (by linarith))
      have h2 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, hy.2])
      nlinarith
  simp only [cos_zero, sub_self, zero_div, ED2_zero_gen] at this
  linarith

theorem Q2_half_le_one (hP2a : 1 / 2 ≤ Fa θ f ψ) (hP2b : Fa θ f (θ / 2) < 1) :
    Q2 θ f (θ / 2) ≤ 1 := by
  have e := Q2_sub_ED2 (f := f) S.hs.ne' (θ / 2)
  have hE := S.ED2_le_half hP2a ⟨by linarith [S.h0], le_max_right _ _⟩
  have hG : Ga θ f (θ / 2) ≤ 1 := by rw [S.Ga_m]; exact hP2b.le
  have hG0 := S.Ga_pos ⟨S.φ_lt_m.le, S.m_lt_χ.le⟩
  have hsn : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [S.h0])
    (by linarith [S.hπ, S.h0])
  have hθ : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hc1 := neg_one_le_cos (θ / 2)
  have hpy := sin_sq_add_cos_sq (θ / 2)
  have hcos : 0 ≤ cos (θ / 2) := (cos_pos_of_mem_Ioo ⟨by linarith [S.h0, pi_pos], S.m_lt⟩).le
  have : sin θ * Ga θ f (θ / 2) * sin (θ / 2) ≤ sin θ * sin (θ / 2) := by
    have := mul_le_mul_of_nonneg_left hG (mul_nonneg S.hs.le hsn)
    nlinarith
  have key : (1 - cos (θ / 2)) / 2 + sin θ * sin (θ / 2) ≤ 1 := by
    rw [hθ]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ cos (θ / 2) + 1)
      (sq_nonneg (2 * cos (θ / 2) - 1))]
  linarith

theorem Q2_le_one_core (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x)
    (hFG : ∀ x ∈ Icc 0 φ, Fa θ f x < Ga θ f x) (hP2a : 1 / 2 ≤ Fa θ f ψ)
    (hP2b : Fa θ f (θ / 2) < 1) {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) : Q2 θ f x ≤ 1 := by
  rw [← Q2_sub S.hs.ne' S.hf x]
  have : Q2 θ f (θ - x) ≤ Q2 θ f (θ / 2) := (S.Q2_strictMonoOn hG hFG).monotoneOn ⟨by linarith [hx.2, S.hφ], by linarith [hx.1]⟩
    ⟨by linarith [S.h0], le_rfl⟩ (by linarith [hx.1])
  exact this.trans (S.Q2_half_le_one hP2a hP2b)

/-! ### The rectangle in the cap (Lemma 13.3.3) -/

theorem hasDerivAt_avalCa (t : ℝ) {x : ℝ} (hx : x ∉ breaks θ φ ψ) :
    HasDerivAt (fun x => aval θ f t (Ca1 θ f x) (Ca2 θ f x))
      (rhoT θ φ ψ f x * sin (t - x)) x := by
  refine (hasDerivAt_aval_along t (S.hasDerivAt_Ca1 hx) (S.hasDerivAt_Ca2 hx)).congr_deriv ?_
  have e : sin (t - x) = sin (θ - x) * cos (θ - t) - cos (θ - x) * sin (θ - t) := by
    rw [← sin_sub]; ring_nf
  rw [e]; ring

theorem continuous_avalCa (t : ℝ) :
    Continuous (fun x => aval θ f t (Ca1 θ f x) (Ca2 θ f x)) :=
  continuous_aval_along t (continuous_Ca1 S.hf) (continuous_Ca2 S.hf)

theorem intervalIntegrable_rhoT_mul {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) :
    IntervalIntegrable (fun x => rhoT θ φ ψ f x * k x) volume a b :=
  (S.intervalIntegrable_rhoT a b).mul_continuousOn hk.continuousOn

theorem avalCa_le {t a : ℝ} (hta : t ≤ a) (ha : a ≤ θ) (htθ : 0 ≤ t) :
    aval θ f t (Ca1 θ f a) (Ca2 θ f a) ≤ 0 := by
  have := le_of_deriv_off (h := fun x => -aval θ f t (Ca1 θ f x) (Ca2 θ f x))
    (breaks_countable θ φ ψ) (S.continuous_avalCa t).neg
    (fun x hx => (S.hasDerivAt_avalCa t hx).neg) hta
    (S.intervalIntegrable_rhoT_mul (k := fun x => sin (t - x)) (by fun_prop) t a).neg
    fun x hx => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (S.rhoT_nonneg x)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.1]) (by linarith [hx.2, S.hπ])))
  simp only [aval_Ca_self] at this
  linarith

theorem Ca2_self_gen : Ca2 θ f θ = 1 := by simp [Ca2, Y2_self S.hf]

/-- The bottom right corner `(x₀ + ℓ, 0)` of the rectangle is behind every `α`-wall. -/
theorem aval_corner (h23 : 3 * θ ≤ 2 * π) (hP2a : 1 / 2 ≤ Fa θ f ψ) {t : ℝ}
    (ht : t ∈ Icc 0 θ) : aval θ f t (Ca1 θ f θ) 0 ≤ 0 := by
  set s := max t (θ / 2)
  have hts : t ≤ s := le_max_left _ _
  have hsθ : s ≤ θ := max_le ht.2 (by linarith [S.h0])
  have h1 := S.avalCa_le hts hsθ ht.1
  have h2 := le_of_deriv_off
    (h := fun x => -(aval θ f t (Ca1 θ f x) (Ca2 θ f x) - cos (x - t) / 2))
    (h' := fun x => rhoT θ φ ψ f x * sin (x - t) - sin (x - t) / 2)
    (breaks_countable θ φ ψ)
    (((S.continuous_avalCa t).sub (by fun_prop)).neg)
    (fun x hx => by
      have h := ((S.hasDerivAt_avalCa t hx).sub
        (((hasDerivAt_cos (x - t)).comp x ((hasDerivAt_id x).sub_const t)).div_const 2)).neg
      refine h.congr_deriv ?_
      rw [show sin (t - x) = -sin (x - t) by rw [← sin_neg]; ring_nf]
      simp; ring) hsθ
    ((S.intervalIntegrable_rhoT_mul (k := fun x => sin (x - t)) (by fun_prop) s θ).sub
      (Continuous.intervalIntegrable (by fun_prop) _ _))
    fun x hx => by
      have hr := S.rhoT_ge_half hP2a (r := x)
        ((min_le_right _ _).trans ((le_max_right t (θ / 2)).trans hx.1))
      have : 0 ≤ sin (x - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
        (by linarith [hx.2, ht.1, S.hπ])
      nlinarith
  rw [S.Ca2_self_gen] at h2
  have e := aval_sub θ f t (Ca1 θ f θ) 0 (Ca1 θ f θ) 1
  simp only [sub_self, zero_mul, add_zero, zero_sub] at e
  -- `cos (s - t) + cos (θ - t) ≥ 0`
  have hcs : -cos (θ - t) ≤ cos (s - t) := by
    rw [← cos_pi_sub]
    refine cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [ht.1]) ?_
    have : s ≤ π - θ + 2 * t := max_le (by linarith [ht.1, S.hπ]) (by linarith [ht.1])
    linarith
  linarith


theorem aval_rect (h23 : 3 * θ ≤ 2 * π) (hP2a : 1 / 2 ≤ Fa θ f ψ) {t : ℝ} (ht : t ∈ Icc 0 θ)
    {x y : ℝ} (hx : x ≤ Ca1 θ f θ) (hy : y ∈ Icc 0 1) : aval θ f t x y ≤ 0 := by
  have h0 := S.aval_corner h23 hP2a ht
  have h1 := S.avalCa_le ht.2 le_rfl ht.1
  rw [S.Ca2_self_gen] at h1
  have e1 := aval_sub θ f t x y (Ca1 θ f θ) 0
  have e2 := aval_sub θ f t (Ca1 θ f θ) 1 (Ca1 θ f θ) 0
  have hsn : 0 ≤ sin (θ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1, S.hπ])
  have : (x - Ca1 θ f θ) * sin (θ - t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsn
  have hc : cos (θ - t) = aval θ f t (Ca1 θ f θ) 1 - aval θ f t (Ca1 θ f θ) 0 := by
    rw [e2]; ring
  rw [hc] at e1
  nlinarith [mul_nonneg (by linarith [hy.2] : (0 : ℝ) ≤ 1 - y) (neg_nonneg.mpr h0),
    mul_nonneg hy.1 (neg_nonneg.mpr h1)]

theorem ED1_zero_eq : ED1 θ f 0 = Mid θ f - Ca1 θ f θ := by
  simp only [ED1, sin_zero, add_zero, Cb1_eq S.hf, sub_zero]

/-- **The rectangle `[x₀ - ℓ, x₀ + ℓ] × [0, 1]` lies in the cap** (Lemma 13.3.3). -/
theorem inCap_rect (h23 : 3 * θ ≤ 2 * π) (hP2a : 1 / 2 ≤ Fa θ f ψ) {x y : ℝ}
    (hx : x ∈ Icc (ED1 θ f 0) (Mid θ f - ED1 θ f 0)) (hy : y ∈ Icc (0 : ℝ) 1) :
    InCap θ f x y := by
  rw [S.ED1_zero_eq] at hx
  refine ⟨hy.1, hy.2, fun t ht => ⟨S.aval_rect h23 hP2a ht (by linarith [hx.2]) hy, ?_⟩⟩
  rw [bval_eq_aval S.hf]
  exact S.aval_rect h23 hP2a ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith [hx.1]) hy

end OSetup

/-! ### The loss weight `(r - π/2)₊` -/

/-- `(r - π/2)₊`, an upper bound for `(-cos r)₊`. -/
def wpos (r : ℝ) : ℝ := max (r - π / 2) 0

/-- A primitive of `wpos`. -/
def Wsq (r : ℝ) : ℝ := max (r - π / 2) 0 ^ 2 / 2

theorem wpos_nonneg (r : ℝ) : 0 ≤ wpos r := le_max_right _ _

theorem continuous_wpos : Continuous wpos :=
  (continuous_id.sub continuous_const).max continuous_const

theorem neg_wpos_le_cos {r : ℝ} (hr : -(π / 2) ≤ r) : -wpos r ≤ cos r := by
  unfold wpos
  rcases le_total r (π / 2) with h | h
  · rw [max_eq_right (by linarith)]
    simpa using cos_nonneg_of_mem_Icc ⟨hr, h⟩
  · rw [max_eq_left (by linarith)]
    have := sin_le (x := r - π / 2) (by linarith)
    rw [sin_sub_pi_div_two] at this
    linarith

theorem Wsq_of_le {r : ℝ} (hr : r ≤ π / 2) : Wsq r = 0 := by
  simp [Wsq, max_eq_right (by linarith : r - π / 2 ≤ 0)]

theorem integral_wpos (a b : ℝ) : ∫ r in a..b, wpos r = Wsq b - Wsq a := by
  refine integral_eq_sub_of_deriv_off (countable_singleton (π / 2))
    (((continuous_id.sub continuous_const).max continuous_const).pow 2 |>.div_const 2)
    (fun x hx => ?_) (continuous_wpos.intervalIntegrable _ _)
  rcases lt_or_gt_of_ne (show x ≠ π / 2 from hx) with h | h
  · have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] Wsq :=
      eventuallyEq_of_mem (Iio_mem_nhds h) fun y hy => (Wsq_of_le (le_of_lt hy)).symm
    rw [show wpos x = 0 from max_eq_right (by linarith)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev.symm
  · have hev : (fun y => (y - π / 2) ^ 2 / 2) =ᶠ[𝓝 x] Wsq :=
      eventuallyEq_of_mem (Ioi_mem_nhds h) fun y hy => by
        simp only [Wsq, max_eq_left (by linarith [mem_Ioi.mp hy] : 0 ≤ y - π / 2)]
    rw [show wpos x = x - π / 2 from max_eq_left (by linarith)]
    refine ((((hasDerivAt_id x).sub_const (π / 2)).pow 2).div_const 2).congr_of_eventuallyEq
      hev.symm |>.congr_deriv ?_
    simp

namespace OSetup

variable {θ φ ψ : ℝ} {f : ℝ → ℝ} (S : OSetup θ φ ψ f)
include S

/-! ### The width (Lemma 13.3.6) -/

theorem ED1_phaseI {y : ℝ} (hy : y ∈ Icc 0 φ) : ED1 θ f y = ED1 θ f 0 + sin y / 2 := by
  have hc : ContinuousOn (fun x => ED1 θ f x - sin x / 2) (Icc 0 φ) :=
    ((continuous_ED1 S.hf).sub (continuous_sin.div_const 2)).continuousOn
  have hd : ∀ x ∈ Ioo 0 φ, HasDerivAt (fun x => ED1 θ f x - sin x / 2) 0 x := fun x hx => by
    have h := (S.hasDerivAt_ED1 (not_breaksD S (by linarith [hx.2, S.φ_lt_θφ])
      (by linarith [hx.2, S.hφψ]) hx.2.ne)).sub ((hasDerivAt_sin x).div_const 2)
    rw [S.rhoT_of_V (by linarith [hx.2])] at h
    exact h.congr_deriv (by ring)
  have h1 := monotoneOn_Icc_of_deriv hc hd (fun _ _ => le_rfl) ⟨le_rfl, S.hφ.le⟩ hy hy.1
  have h2 := antitoneOn_Icc_of_deriv hc hd (fun _ _ => le_rfl) ⟨le_rfl, S.hφ.le⟩ hy hy.1
  simp only [sin_zero, zero_div, sub_zero] at h1 h2
  linarith

/-- The weight of the tail loss: `1 - ρ_β = (1 - F)/2` on `[φ, ψ]`. -/
def kT (θ : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ := (1 - Fa θ f r) / 2 * wpos r

theorem continuous_kT : Continuous (kT θ f) := by
  have := continuous_Fa (θ := θ) S.hf
  have := continuous_wpos
  unfold kT; fun_prop

theorem continuous_kC : Continuous (fun r => Fa θ f r * wpos r) := by
  have := continuous_Fa (θ := θ) S.hf
  have := continuous_wpos
  fun_prop

theorem Fa_lt_one_tail {r : ℝ} (hr : r ∈ Icc φ ψ) : Fa θ f r < 1 := by
  have := S.Fa_le ⟨hr.1, hr.2.trans S.hψχ.le⟩ ⟨S.hφψ.le, S.hψχ.le⟩ hr.2
  rw [← S.Ga_T] at this
  linarith [S.Ga_T_lt_one]

theorem ED1_tail_ge {y : ℝ} (hy : y ∈ Icc φ ψ) :
    ED1 θ f φ ≤ ED1 θ f y + ∫ r in φ..y, kT θ f r := by
  have hk := S.continuous_kT
  have hI : ∀ x, HasDerivAt (fun y => ∫ r in φ..y, kT θ f r) (kT θ f x) x := fun x =>
    (hk.integral_hasStrictDerivAt φ x).hasDerivAt
  have hc : Continuous (fun y => ED1 θ f y + ∫ r in φ..y, kT θ f r) :=
    (continuous_ED1 S.hf).add (continuous_iff_continuousAt.mpr fun x => (hI x).continuousAt)
  have hm := monotoneOn_Icc_of_deriv (a := φ) (b := ψ) hc.continuousOn
    (fun x hx => (S.hasDerivAt_ED1 (not_breaksD S (by linarith [hx.2, S.hψχ]) hx.2.ne
      hx.1.ne')).add (hI x)) fun x hx => by
      rw [S.rhoT_of_IV (by linarith [hx.2]) (by linarith [hx.1]), Ga_eq, sub_sub_cancel, kT]
      have h1 := S.Fa_lt_one_tail ⟨hx.1.le, hx.2.le⟩
      have h2 := neg_wpos_le_cos (r := x) (by linarith [hx.1, S.hφ, pi_pos])
      nlinarith
  have := hm ⟨le_rfl, S.hφψ.le⟩ hy hy.1
  simp only [intervalIntegral.integral_same, add_zero] at this
  exact this

theorem Q1_core_ge {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) :
    Q1 θ f (θ - φ) ≤ Q1 θ f x + ∫ r in x..θ - φ, Fa θ f r * wpos r := by
  have hk := S.continuous_kC
  have hI : ∀ z, HasDerivAt (fun y => ∫ r in θ - φ..y, Fa θ f r * wpos r)
      (Fa θ f z * wpos z) z := fun z => (hk.integral_hasStrictDerivAt _ z).hasDerivAt
  have hc : Continuous (fun y => Q1 θ f y - ∫ r in θ - φ..y, Fa θ f r * wpos r) :=
    (continuous_Q1 S.hf).sub (continuous_iff_continuousAt.mpr fun z => (hI z).continuousAt)
  have ha := antitoneOn_Icc_of_deriv (a := θ / 2) (b := θ - φ) hc.continuousOn
    (fun z _ => (hasDerivAt_Q1 S.hs.ne' S.hf z).sub (hI z)) fun z hz => by
      have hz' : z ∈ Icc φ (θ - φ) := ⟨by linarith [hz.1, S.φ_lt_m], hz.2.le⟩
      have hG := S.Ga_pos hz'
      have hF := S.Fa_pos hz'
      have hcos : 0 ≤ cos (θ - z) := cos_nonneg_of_mem_Icc
        ⟨by linarith [hz.2, S.hφ, pi_pos], by linarith [hz.1, S.m_lt]⟩
      have h2 := neg_wpos_le_cos (r := z) (by linarith [hz.1, S.h0, pi_pos])
      nlinarith [mul_nonneg hG.le hcos]
  have := ha hx ⟨S.m_lt_χ.le, le_rfl⟩ hx.2
  simp only [intervalIntegral.integral_same, sub_zero] at this
  rw [intervalIntegral.integral_symm] at this
  linarith

omit S in
theorem ii {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) : IntervalIntegrable g volume a b :=
  hg.intervalIntegrable a b

/-- The total loss of horizontal gain along the tail and the core (Lemma 13.3.6, "Width"). -/
theorem loss_le {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) :
    (∫ r in φ..ψ, kT θ f r) + (∫ r in x..θ - φ, Fa θ f r * wpos r) ≤
      Ga θ f φ * Wsq (θ - φ) := by
  set C := Ga θ f φ
  have hC := S.one_lt_Ga_phi
  have hkT := S.continuous_kT
  have hkC := S.continuous_kC
  have hCw : Continuous (fun r => C * wpos r) := continuous_const.mul continuous_wpos
  have htot : ∫ r in φ..θ - φ, C * wpos r = C * Wsq (θ - φ) := by
    rw [intervalIntegral.integral_const_mul, integral_wpos,
      Wsq_of_le (r := φ) (by linarith [S.φ_lt_m, S.m_lt]), sub_zero]
  have hFC : ∀ r ∈ Icc φ (θ - φ), Fa θ f r ≤ C := fun r hr =>
    S.Fa_le hr ⟨S.φ_lt_θφ.le, le_rfl⟩ hr.2
  have bT : ∀ a b, φ ≤ a → a ≤ b → b ≤ θ - φ →
      ∫ r in a..b, kT θ f r ≤ ∫ r in a..b, C * wpos r := fun a b ha hab hb =>
    intervalIntegral.integral_mono_on hab (ii hkT _ _) (ii hCw _ _) fun r hr => by
      have := S.Fa_pos ⟨ha.trans hr.1, hr.2.trans hb⟩
      unfold kT
      nlinarith [wpos_nonneg r]
  have bC : ∀ a b, φ ≤ a → a ≤ b → b ≤ θ - φ →
      ∫ r in a..b, Fa θ f r * wpos r ≤ ∫ r in a..b, C * wpos r := fun a b ha hab hb =>
    intervalIntegral.integral_mono_on hab (ii hkC _ _) (ii hCw _ _) fun r hr =>
      mul_le_mul_of_nonneg_right (hFC r ⟨ha.trans hr.1, hr.2.trans hb⟩) (wpos_nonneg r)
  have hxφ : φ ≤ x := by linarith [hx.1, S.φ_lt_m]
  rcases le_total ψ x with h | h
  · have s1 := intervalIntegral.integral_add_adjacent_intervals (ii hCw φ ψ) (ii hCw ψ x)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (ii hCw φ x) (ii hCw x (θ - φ))
    have p : 0 ≤ ∫ r in ψ..x, C * wpos r := intervalIntegral.integral_nonneg h fun r _ =>
      mul_nonneg (by linarith) (wpos_nonneg r)
    have := bT φ ψ le_rfl S.hφψ.le S.hψχ.le
    have := bC x (θ - φ) hxφ hx.2 le_rfl
    linarith
  · have t1 := intervalIntegral.integral_add_adjacent_intervals (ii hkT φ x) (ii hkT x ψ)
    have t2 := intervalIntegral.integral_add_adjacent_intervals (ii hkC x ψ) (ii hkC ψ (θ - φ))
    have c1 := intervalIntegral.integral_add_adjacent_intervals (ii hCw φ x) (ii hCw x ψ)
    have c2 := intervalIntegral.integral_add_adjacent_intervals (ii hCw φ ψ) (ii hCw ψ (θ - φ))
    have hmid : (∫ r in x..ψ, kT θ f r) + (∫ r in x..ψ, Fa θ f r * wpos r) ≤
        ∫ r in x..ψ, C * wpos r := by
      rw [← intervalIntegral.integral_add (ii hkT _ _) (ii hkC _ _)]
      refine intervalIntegral.integral_mono_on h ((ii hkT _ _).add (ii hkC _ _)) (ii hCw _ _)
        fun r hr => ?_
      have := hFC r ⟨hxφ.trans hr.1, hr.2.trans S.hψχ.le⟩
      unfold kT
      nlinarith [wpos_nonneg r]
    have := bT φ x le_rfl hxφ (h.trans S.hψχ.le)
    have := bC ψ (θ - φ) S.hφψ.le S.hψχ.le le_rfl
    linarith

omit S in
theorem loss_lt (hP4 : Ga θ f φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ) :
    Ga θ f φ * Wsq (θ - φ) < sin φ / 2 := by
  unfold Wsq; linarith

theorem junction1 : ED1 θ f ψ = Q1 θ f (θ - φ) :=
  (junction_of_matching S.hs.ne' S.hf S.matching).1

theorem junction2 : ED2 θ f ψ = Q2 θ f (θ - φ) :=
  (junction_of_matching S.hs.ne' S.hf S.matching).2

theorem tail_int_le {y : ℝ} (hy : y ∈ Icc φ ψ) :
    ∫ r in φ..y, kT θ f r ≤ ∫ r in φ..ψ, kT θ f r := by
  have hkT := S.continuous_kT
  have := intervalIntegral.integral_add_adjacent_intervals (ii hkT φ y) (ii hkT y ψ)
  have : 0 ≤ ∫ r in y..ψ, kT θ f r := intervalIntegral.integral_nonneg hy.2 fun r hr => by
    have := S.Fa_lt_one_tail ⟨hy.1.trans hr.1, hr.2⟩
    unfold kT
    exact mul_nonneg (by linarith) (wpos_nonneg r)
  linarith

/-- The `D`-tail gains horizontal distance: `E_D(y)₁ > E_D(0)₁ = x₀ - ℓ` for `0 < y ≤ ψ`. -/
theorem ED1_gt (hP4 : Ga θ f φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ) {y : ℝ}
    (hy : y ∈ Ioc 0 ψ) : ED1 θ f 0 < ED1 θ f y := by
  rcases le_total y φ with h | h
  · rw [S.ED1_phaseI ⟨hy.1.le, h⟩]
    have := sin_pos_of_pos_of_lt_pi hy.1 (by linarith [S.φ_lt_m, S.m_lt, pi_pos])
    linarith
  · have h1 := S.ED1_tail_ge ⟨h, hy.2⟩
    have h2 := S.tail_int_le ⟨h, hy.2⟩
    have h3 := S.loss_le ⟨S.m_lt_χ.le, le_rfl⟩
    simp only [intervalIntegral.integral_same, add_zero] at h3
    have h4 := loss_lt hP4
    rw [S.ED1_phaseI ⟨S.hφ.le, le_rfl⟩] at h1
    linarith

/-- The core gains horizontal distance: `q(x)₁ > x₀ - ℓ` for `θ/2 ≤ x ≤ θ - φ`. -/
theorem Q1_gt (hP4 : Ga θ f φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ) {x : ℝ}
    (hx : x ∈ Icc (θ / 2) (θ - φ)) : ED1 θ f 0 < Q1 θ f x := by
  have h0 := S.Q1_core_ge hx
  have h1 := S.ED1_tail_ge ⟨S.hφψ.le, le_rfl⟩
  have h3 := S.loss_le hx
  have h4 := loss_lt hP4
  rw [S.ED1_phaseI ⟨S.hφ.le, le_rfl⟩] at h1
  rw [← S.junction1] at h0
  linarith

/-! ### The two halves of the niche boundary (Lemma 13.3.6, "Finally"; Theorem 13.5.4, (N1)) -/

theorem Q1_sub_ED1 (t : ℝ) : Q1 θ f t - ED1 θ f t = sin θ * Ga θ f t * cos t := by
  have hs := S.hs.ne'
  simp only [Q1, ED1, Cb1, Ga]
  field_simp
  ring

theorem Q1_half : Q1 θ f (θ / 2) = Mid θ f / 2 := by
  have := Q1_sub S.hs.ne' S.hf (θ / 2)
  rw [show θ - θ / 2 = θ / 2 by ring] at this
  linarith

/-- **The `D`-tail stays left of the axis**: its abscissa is greatest at `min (ψ, π/2)`, where it
is still below `x₀ = M/2` (Lemma 13.3.6). -/
theorem sideD (hP2b : Fa θ f (θ / 2) < 1) : ∀ x ∈ Icc 0 ψ, ED1 θ f x < Mid θ f / 2 := by
  intro x hx
  set w := max (θ / 2) (min ψ (π / 2)) with hw
  have hw1 : θ / 2 ≤ w := le_max_left _ _
  have hw2 : w ≤ π / 2 := max_le S.m_lt.le (min_le_right _ _)
  have hθw : min (θ - ψ) (θ / 2) ≤ θ - w := by
    rcases le_total (θ / 2) (min ψ (π / 2)) with h | h
    · rw [hw, max_eq_right h]
      exact (min_le_left _ _).trans (by linarith [min_le_left ψ (π / 2)])
    · rw [hw, max_eq_left h]
      exact (min_le_right _ _).trans (by linarith)
  have hwc : w ∈ Icc φ (θ - φ) := ⟨by linarith [S.φ_lt_m], by
    rcases le_total (θ / 2) (min ψ (π / 2)) with h | h
    · rw [hw, max_eq_right h]; linarith [min_le_left ψ (π / 2), S.hψχ]
    · rw [hw, max_eq_left h]; exact S.m_lt_χ.le⟩
  -- the abscissa of the tail is greatest at `w`
  have step1 : ED1 θ f x ≤ ED1 θ f w := by
    rcases le_or_gt x w with h | h
    · refine S.ED1_le_of h fun r hr => mul_nonneg ?_ (cos_nonneg_of_mem_Icc
        ⟨by linarith [hr.1, hx.1, pi_pos], hr.2.trans hw2⟩)
      have := S.rhoT_le_one' hP2b (r := θ - r) (hθw.trans (by linarith [hr.2]))
      linarith
    · have hψ : π / 2 < ψ := by
        by_contra hn
        push Not at hn
        have : min ψ (π / 2) = ψ := min_eq_left hn
        have : ψ ≤ w := by rw [hw, this]; exact le_max_right _ _
        linarith [hx.2]
      have hwπ : w = π / 2 := le_antisymm hw2 (by
        rw [hw, min_eq_right hψ.le]; exact le_max_right _ _)
      refine S.ED1_ge_of h.le fun r hr => mul_nonpos_of_nonneg_of_nonpos ?_
        (cos_nonpos_of_pi_div_two_le_of_le (by linarith [hr.1]) (by linarith [hr.2, hx.2,
          S.ψ_lt_θ, S.hπ]))
      have := S.rhoT_le_one' hP2b (r := θ - r) ((min_le_left _ _).trans (by linarith [hr.2, hx.2]))
      linarith
  -- and there it is left of the axis
  have e := S.Q1_sub_ED1 w
  have hG := S.Ga_pos hwc
  have hcw : 0 ≤ cos w := cos_nonneg_of_mem_Icc ⟨by linarith [S.h0, pi_pos], hw2⟩
  rcases eq_or_lt_of_le hw1 with h | h
  · have hc : 0 < cos w := by rw [← h]; exact cos_pos_of_mem_Ioo ⟨by linarith [S.h0, pi_pos], S.m_lt⟩
    have := mul_pos (mul_pos S.hs hG) hc
    have hq := S.Q1_half
    rw [h] at hq
    linarith
  · have hanti : StrictAntiOn (Q1 θ f) (Icc (θ / 2) w) := by
      refine strictAntiOn_Icc_of_deriv (continuous_Q1 S.hf).continuousOn
        (fun z _ => hasDerivAt_Q1 S.hs.ne' S.hf z) fun z hz => ?_
      have hz' : z ∈ Icc φ (θ - φ) := ⟨by linarith [hz.1, S.φ_lt_m], by linarith [hz.2, hwc.2]⟩
      have hGz := S.Ga_pos hz'
      have hFz := S.Fa_pos hz'
      have h1 : 0 ≤ cos (θ - z) := cos_nonneg_of_mem_Icc
        ⟨by linarith [hz.2, hw2, S.h0], by linarith [hz.1, S.m_lt]⟩
      have h2 : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [hz.1, S.h0, pi_pos],
        by linarith [hz.2]⟩
      nlinarith [mul_nonneg hGz.le h1, mul_pos hFz h2]
    have := hanti ⟨le_rfl, hw1⟩ ⟨hw1, le_rfl⟩ h
    have := mul_nonneg (mul_nonneg S.hs.le hG.le) hcw
    linarith [S.Q1_half]

/-- **Strict clearance of the core** (Lemma 8.5.2 (ii), mirrored, strict inside the core):
for `t ∈ [φ, θ - φ]` and `φ < y < t`, `A_{q(y)}(t) > -1`. -/
theorem avalQ_gt {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) {y : ℝ} (hy : y ∈ Ioo φ t) :
    -1 < aval θ f t (Q1 θ f y) (Q2 θ f y) := by
  set h := fun z => aval θ f t (Q1 θ f z) (Q2 θ f z) with hh
  set h' := fun z => Ga θ f z * sin (t - z) - Fa θ f z * sin (θ - t + z) with hh'
  have ht' : t ∈ Icc φ θ := ⟨ht.1, ht.2.trans (by linarith [S.hφ])⟩
  have hge : ∀ z ∈ Icc φ t, -1 ≤ h z := fun z hz =>
    S.avalQ_ge ht' ⟨hz.1, le_min hz.2 (hz.2.trans ht.2)⟩
  have hd : ∀ z, HasDerivAt h (h' z) z := fun z => S.hasDerivAt_avalQ t z
  have hmin : ∀ z ∈ Ioo φ t, h z = -1 → h' z = 0 := fun z hz hz1 => by
    have : IsLocalMin h z := Filter.eventually_of_mem (Icc_mem_nhds hz.1 hz.2)
      fun w hw => by rw [hz1]; exact hge w hw
    exact this.hasDerivAt_eq_zero (hd z)
  by_contra hn
  push Not at hn
  have hy1 : h y = -1 := le_antisymm hn (hge y (Ioo_subset_Icc_self hy))
  have hy' := hmin y hy hy1
  have hsign : ∀ z ∈ Ioo y t, h' z ≤ 0 := fun z hz =>
    S.avalQ_sign_once ht' ht.2 le_rfl y z hy ⟨hy.1.trans hz.1, hz.2⟩ hz.1.le hy'.le
  have hanti : AntitoneOn h (Icc y t) :=
    antitoneOn_Icc_of_deriv (S.continuous_avalQ t).continuousOn (fun z _ => hd z) hsign
  have hconst : ∀ z ∈ Ioo y t, h' z = 0 := fun z hz => by
    have := hanti ⟨le_rfl, hy.2.le⟩ (Ioo_subset_Icc_self hz) hz.1.le
    exact hmin z ⟨hy.1.trans hz.1, hz.2⟩
      (le_antisymm (by linarith) (hge z ⟨(hy.1.trans hz.1).le, hz.2.le⟩))
  have hcont : Continuous h' := by
    have := continuous_Ga (θ := θ) S.hf
    have := continuous_Fa (θ := θ) S.hf
    rw [hh']; fun_prop
  have hneg : h' t < 0 := by
    have hF := S.Fa_pos ht
    simp only [hh', sub_self, sin_zero, mul_zero, zero_sub, sub_add_cancel]
    nlinarith [mul_pos hF S.hs]
  have A : h' ⁻¹' Iio 0 ∈ 𝓝 t := hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)
  obtain ⟨z, hz1, hz2⟩ :=
    Filter.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds A) (Ioo_mem_nhdsLT hy.2))
  have : h' z < 0 := hz1
  linarith [hconst z hz2]

/-- **The core stays left of the axis on its left half** (Theorem 13.5.4, (N1)). -/
theorem sideQ (hP2b : Fa θ f (θ / 2) < 1) :
    ∀ x ∈ Ioc (θ / 2) (θ - φ), Q1 θ f x < Mid θ f / 2 := by
  intro x hx
  by_contra hn
  push Not at hn
  have hχ : Q1 θ f (θ - φ) < Mid θ f / 2 := by
    rw [← S.junction1]; exact S.sideD hP2b ψ ⟨S.ψ_pos.le, le_rfl⟩
  obtain ⟨x', hx', e⟩ := intermediate_value_Icc' hx.2 (continuous_Q1 S.hf).continuousOn
    ⟨hχ.le, hn⟩
  have hx'χ : x' < θ - φ := lt_of_le_of_ne hx'.2 (fun h => by rw [h] at e; linarith)
  have hsym1 : Q1 θ f (θ - x') = Q1 θ f x' := by rw [Q1_sub S.hs.ne' S.hf, e]; ring
  have hsym2 : Q2 θ f (θ - x') = Q2 θ f x' := Q2_sub S.hs.ne' S.hf x'
  have := S.avalQ_gt (t := x') ⟨by linarith [hx.1, hx'.1, S.φ_lt_m], hx'.2⟩ (y := θ - x')
    ⟨by linarith, by linarith [hx.1, hx'.1]⟩
  rw [hsym1, hsym2, aval_Q_self S.hs.ne'] at this
  exact lt_irrefl _ this

/-! ### Theorem 13.5.4: the niche boundary -/

/-- **The fields of `SigmaData`** for a five-phase datum (Theorem 13.5.4, the steps "Signs and
clearance" to "Simplicity (N1)"), with `a = x₀ - ℓ = E_D(0)₁` and `b = x₀ + ℓ`. -/
theorem sigmaData (h23 : 3 * θ ≤ 2 * π)
    (hF : ∀ x ∈ Icc 0 φ, Fa θ f x ≤ Fa θ f φ)
    (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x)
    (hFG : ∀ x ∈ Icc 0 φ, Fa θ f x < Ga θ f x)
    (hP2a : 1 / 2 ≤ Fa θ f ψ) (hP2b : Fa θ f (θ / 2) < 1)
    (hP4 : Ga θ f φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ) :
    SigmaData θ f φ ψ (ED1 θ f 0) (Mid θ f - ED1 θ f 0) := by
  have hD0 := S.sideD hP2b 0 ⟨le_rfl, S.ψ_pos.le⟩
  refine
    { hf := S.hf
      h0 := S.h0
      hπ := S.hπ
      hφ := S.hφ
      hφm := S.φ_lt_m
      hψ := S.ψ_pos
      hψθ := S.ψ_lt_θ
      junction1 := S.junction1
      junction2 := S.junction2
      ED2_mono := S.ED2_strictMonoOn
      Q2_mono := S.Q2_strictMonoOn hG hFG
      ED2_deriv := S.ED2_deriv
      ED_below := S.ED_below hG
      clearD := S.clearD hF hG
      clearQ := S.clearQ
      rect := fun x hx y hy => S.inCap_rect h23 hP2a hx hy
      rect_mid := by ring
      boxD := fun x hx => ⟨⟨?_, ?_⟩, ?_⟩
      boxQ := fun x hx => ⟨⟨(S.Q1_gt hP4 hx).le, ?_⟩, S.Q2_le_one_core hG hFG hP2a hP2b hx⟩
      sideD := S.sideD hP2b
      sideQ := S.sideQ hP2b }
  · rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]
    · exact (S.ED1_gt hP4 ⟨h, hx.2⟩).le
  · linarith [S.sideD hP2b x hx]
  · have := S.ED2_le_half hP2a ⟨hx.1, hx.2.trans (le_max_left _ _)⟩
    linarith [neg_one_le_cos x]
  · have : Q1 θ f x ≤ Mid θ f / 2 := by
      rcases eq_or_lt_of_le hx.1 with h | h
      · rw [← h, S.Q1_half]
      · exact (S.sideQ hP2b x ⟨h, hx.2⟩).le
    linarith

end OSetup

end FiveSofa

end AngledSofa
