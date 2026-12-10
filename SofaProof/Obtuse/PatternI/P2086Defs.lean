import SofaProof.Obtuse.PatternI.P2086Tool
import SofaProof.Obtuse.PatternI.S1961Defs

/-!
# Section 20.8: the abstract hypotheses of Propositions 20.8.5 and 20.8.6

`ArmSys θ F G ra rb q` collects what the ODE arguments of Section 20.8 (Lemmas 20.8.3, 20.8.4
and Propositions 20.8.5, 20.8.6) use about the arms `F, G`, the densities `ρ_α, ρ_β` and the
corner height `q₂` of a cap. With `s = sin θ`, `c = cos θ`:

* `π/2 < θ < π` and `|c| < h₊ = √3 − 1` (from (15.27), `θc < θ₊`);
* the kinematics (19.5) in integral form on `[0, θ]`: `sF' = 1 + G + cF − ρ_α`,
  `sG' = −1 − F − cG + ρ_β`, with continuous arms and integrable nonnegative densities;
* the boundary values (20.13): `F(0) = G(θ) = c/s²`;
* the refined law a.e. on `[0, θ]` (the parts used: `ρ_α ≤ G⁻` where `F < 0`,
  `ρ_α ≤ Λ⁺(G)` where `F > 0`, `ρ_α = 1 + G`, `G ≤ −1/3` where `F = 0`, and the mirror);
* (20.6): `ρ_α = ρ_β = 0` a.e. on `{q₂ < 0}`;
* Lemma 20.8.1: both formulas for `q₂`;
* Lemma 20.8.2 (the bound used in Lemma 20.8.4): below the floor, `G⁻ < 1 − s` on the left
  half and `F⁻ < 1 − s` on the right half.

`ArmSys.refl` is the reflection `t ↦ θ − t` with the arms exchanged. It is again an `ArmSys`,
which gives every mirror statement for free.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

/-- The abstract hypotheses of Section 20.8 used by Lemmas 20.8.3–20.8.4 and
Propositions 20.8.5–20.8.6. -/
structure ArmSys (θ : ℝ) (F G ra rb q : ℝ → ℝ) : Prop where
  θ_gt : π / 2 < θ
  θ_lt : θ < π
  h_lt : -cos θ < √3 - 1
  Fc : ContinuousOn F (Icc 0 θ)
  Gc : ContinuousOn G (Icc 0 θ)
  raI : IntervalIntegrable ra volume 0 θ
  rbI : IntervalIntegrable rb volume 0 θ
  ra_nn : ∀ t, 0 ≤ ra t
  rb_nn : ∀ t, 0 ≤ rb t
  Fk : ∀ t ∈ Icc 0 θ, F t = F 0 + ∫ x in 0..t, (1 + G x + cos θ * F x - ra x) / sin θ
  Gk : ∀ t ∈ Icc 0 θ, G t = G 0 + ∫ x in 0..t, (-1 - F x - cos θ * G x + rb x) / sin θ
  F0 : F 0 = cos θ / sin θ ^ 2
  Gθ : G θ = cos θ / sin θ ^ 2
  lawA : ∀ᵐ t, t ∈ Icc 0 θ →
    (F t < 0 → ra t ≤ max (-G t) 0) ∧ (0 < F t → ra t ≤ lawPlus (G t)) ∧
    (F t = 0 → ra t = 1 + G t ∧ G t ≤ -(1 / 3))
  lawB : ∀ᵐ t, t ∈ Icc 0 θ →
    (G t < 0 → rb t ≤ max (-F t) 0) ∧ (0 < G t → rb t ≤ lawPlus (F t)) ∧
    (G t = 0 → rb t = 1 + F t ∧ F t ≤ -(1 / 3))
  eq206 : ∀ᵐ t, t ∈ Icc 0 θ → q t < 0 → ra t = 0 ∧ rb t = 0
  qL : ∀ t ∈ Icc 0 θ, q t = (∫ r in 0..t, sin r * (1 - rb r)) + sin θ * G t * sin t
  qR : ∀ t ∈ Icc 0 θ, q t = (∫ r in t..θ, sin (θ - r) * (1 - ra r)) + sin θ * F t * sin (θ - t)
  startL : ∀ t ∈ Icc 0 (θ / 2), q t < 0 → -G t < 1 - sin θ
  startR : ∀ t ∈ Icc (θ / 2) θ, q t < 0 → -F t < 1 - sin θ

/-- Absolute continuity only depends on the values on the interval. -/
lemma ac_congr {f g : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (h : EqOn f g (uIcc a b)) : AbsolutelyContinuousOnInterval g a b := by
  unfold AbsolutelyContinuousOnInterval at *
  refine hf.congr' ?_
  rw [EventuallyEq, eventually_inf_principal]
  refine Eventually.of_forall fun E hE => Finset.sum_congr rfl fun i hi => ?_
  simp only [AbsolutelyContinuousOnInterval.disjWithin, mem_ofPred_eq] at hE
  rw [h (hE.1 i hi).1, h (hE.1 i hi).2]

/-- A.e. statements are invariant under `t ↦ θ − t`. -/
lemma ae_refl {θ : ℝ} {P : ℝ → Prop} (h : ∀ᵐ t, P t) : ∀ᵐ t, P (θ - t) :=
  (volume.measurePreserving_sub_left θ).quasiMeasurePreserving.ae h

lemma mem_Icc_refl {θ t : ℝ} (ht : t ∈ Icc 0 θ) : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2],
  by linarith [ht.1]⟩

lemma mem_Ioo_refl {θ t : ℝ} (ht : t ∈ Ioo 0 θ) : θ - t ∈ Ioo 0 θ := ⟨by linarith [ht.2],
  by linarith [ht.1]⟩

namespace ArmSys

variable {θ : ℝ} {F G ra rb q : ℝ → ℝ} (S : ArmSys θ F G ra rb q)
include S

lemma s_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [S.θ_gt, pi_pos]) S.θ_lt

lemma c_neg : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt S.θ_gt (by linarith [S.θ_lt, pi_pos])

lemma θ_pos : 0 < θ := by linarith [S.θ_gt, pi_pos]

/-- The integrand of the `F` equation. -/
def gF (θ : ℝ) (F G ra : ℝ → ℝ) (x : ℝ) : ℝ := (1 + G x + cos θ * F x - ra x) / sin θ

/-- The integrand of the `G` equation. -/
def gG (θ : ℝ) (F G rb : ℝ → ℝ) (x : ℝ) : ℝ := (-1 - F x - cos θ * G x + rb x) / sin θ

lemma gF_int : IntervalIntegrable (gF θ F G ra) volume 0 θ := by
  have hF : IntervalIntegrable F volume 0 θ :=
    (S.Fc.mono (by rw [uIcc_of_le S.θ_pos.le])).intervalIntegrable
  have hG : IntervalIntegrable G volume 0 θ :=
    (S.Gc.mono (by rw [uIcc_of_le S.θ_pos.le])).intervalIntegrable
  unfold gF
  exact ((((intervalIntegrable_const).add hG).add (hF.const_mul _)).sub S.raI).div_const _

lemma gG_int : IntervalIntegrable (gG θ F G rb) volume 0 θ := by
  have hF : IntervalIntegrable F volume 0 θ :=
    (S.Fc.mono (by rw [uIcc_of_le S.θ_pos.le])).intervalIntegrable
  have hG : IntervalIntegrable G volume 0 θ :=
    (S.Gc.mono (by rw [uIcc_of_le S.θ_pos.le])).intervalIntegrable
  unfold gG
  exact ((((intervalIntegrable_const).sub hF).sub (hG.const_mul _)).add S.rbI).div_const _

lemma acF : AbsolutelyContinuousOnInterval F 0 θ := by
  have h := (ac_of_contDiff (a := 0) (b := θ) (contDiff_const (c := F 0))).fun_add
    (S.gF_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  exact ac_congr h (fun t ht => by
    rw [uIcc_of_le S.θ_pos.le] at ht
    simp only [S.Fk t ht, gF])

lemma acG : AbsolutelyContinuousOnInterval G 0 θ := by
  have h := (ac_of_contDiff (a := 0) (b := θ) (contDiff_const (c := G 0))).fun_add
    (S.gG_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  exact ac_congr h (fun t ht => by
    rw [uIcc_of_le S.θ_pos.le] at ht
    simp only [S.Gk t ht, gG])

lemma dF : ∀ᵐ t, t ∈ Ioo 0 θ → HasDerivAt F (gF θ F G ra t) t := by
  filter_upwards [S.gF_int.ae_hasDerivAt_integral] with t ht htI
  have hI : t ∈ uIcc 0 θ := by rw [uIcc_of_le S.θ_pos.le]; exact Ioo_subset_Icc_self htI
  have h1 := ((ht hI 0 (by simp)).const_add (F 0))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds htI.1 htI.2] with x hx
  simp only [S.Fk x (Ioo_subset_Icc_self hx), gF]

lemma dG : ∀ᵐ t, t ∈ Ioo 0 θ → HasDerivAt G (gG θ F G rb t) t := by
  filter_upwards [S.gG_int.ae_hasDerivAt_integral] with t ht htI
  have hI : t ∈ uIcc 0 θ := by rw [uIcc_of_le S.θ_pos.le]; exact Ioo_subset_Icc_self htI
  have h1 := ((ht hI 0 (by simp)).const_add (G 0))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds htI.1 htI.2] with x hx
  simp only [S.Gk x (Ioo_subset_Icc_self hx), gG]

lemma derivF : ∀ᵐ t, t ∈ Ioo 0 θ → deriv F t = gF θ F G ra t := ae_deriv_eq S.dF

lemma derivG : ∀ᵐ t, t ∈ Ioo 0 θ → deriv G t = gG θ F G rb t := ae_deriv_eq S.dG

/-- The reflection `t ↦ θ − t`, exchanging the arms and the densities, is again an `ArmSys`. -/
theorem refl : ArmSys θ (fun t => G (θ - t)) (fun t => F (θ - t)) (fun t => rb (θ - t))
    (fun t => ra (θ - t)) (fun t => q (θ - t)) where
  θ_gt := S.θ_gt
  θ_lt := S.θ_lt
  h_lt := S.h_lt
  Fc := S.Gc.comp (by fun_prop) (fun t ht => mem_Icc_refl ht)
  Gc := S.Fc.comp (by fun_prop) (fun t ht => mem_Icc_refl ht)
  raI := by simpa using (S.rbI.comp_sub_left θ).symm
  rbI := by simpa using (S.raI.comp_sub_left θ).symm
  ra_nn := fun t => S.rb_nn _
  rb_nn := fun t => S.ra_nn _
  Fk := by
    intro t ht
    have h1 := S.Gk (θ - t) (mem_Icc_refl ht)
    have h2 := S.Gk θ ⟨S.θ_pos.le, le_rfl⟩
    have hsub : uIcc 0 (θ - t) ⊆ uIcc 0 θ := by
      rw [uIcc_of_le S.θ_pos.le, uIcc_of_le (show (0:ℝ) ≤ θ - t by linarith [ht.2])]
      exact Icc_subset_Icc le_rfl (by linarith [ht.1])
    have hi1 : IntervalIntegrable (gG θ F G rb) volume 0 (θ - t) :=
      S.gG_int.mono_set hsub
    have h3 := intervalIntegral.integral_interval_sub_left hi1 S.gG_int
    have h4 : ∫ x in (0:ℝ)..t, (1 + F (θ - x) + cos θ * G (θ - x) - rb (θ - x)) / sin θ =
        -∫ x in (0:ℝ)..t, gG θ F G rb (θ - x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [gG]; ring
    rw [h4, intervalIntegral.integral_comp_sub_left (gG θ F G rb) θ, sub_zero]
    rw [intervalIntegral.integral_symm (θ - t) θ] at h3
    simp only [gG] at h3 h1 h2 ⊢
    linarith
  Gk := by
    intro t ht
    have h1 := S.Fk (θ - t) (mem_Icc_refl ht)
    have h2 := S.Fk θ ⟨S.θ_pos.le, le_rfl⟩
    have hsub : uIcc 0 (θ - t) ⊆ uIcc 0 θ := by
      rw [uIcc_of_le S.θ_pos.le, uIcc_of_le (show (0:ℝ) ≤ θ - t by linarith [ht.2])]
      exact Icc_subset_Icc le_rfl (by linarith [ht.1])
    have hi1 : IntervalIntegrable (gF θ F G ra) volume 0 (θ - t) :=
      S.gF_int.mono_set hsub
    have h3 := intervalIntegral.integral_interval_sub_left hi1 S.gF_int
    have h4 : ∫ x in (0:ℝ)..t, (-1 - G (θ - x) - cos θ * F (θ - x) + ra (θ - x)) / sin θ =
        -∫ x in (0:ℝ)..t, gF θ F G ra (θ - x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [gF]; ring
    rw [h4, intervalIntegral.integral_comp_sub_left (gF θ F G ra) θ, sub_zero]
    rw [intervalIntegral.integral_symm (θ - t) θ] at h3
    simp only [gF] at h3 h1 h2 ⊢
    linarith
  F0 := by simpa using S.Gθ
  Gθ := by simpa using S.F0
  lawA := by
    filter_upwards [ae_refl (θ := θ) S.lawB] with t ht htI using ht (mem_Icc_refl htI)
  lawB := by
    filter_upwards [ae_refl (θ := θ) S.lawA] with t ht htI using ht (mem_Icc_refl htI)
  eq206 := by
    filter_upwards [ae_refl (θ := θ) S.eq206] with t ht htI hq
    exact (ht (mem_Icc_refl htI) hq).symm
  qL := by
    intro t ht
    rw [S.qR (θ - t) (mem_Icc_refl ht)]
    have : ∫ r in (0:ℝ)..t, sin r * (1 - ra (θ - r)) =
        ∫ r in (0:ℝ)..t, (fun y => sin (θ - y) * (1 - ra y)) (θ - r) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [sub_sub_cancel]
    rw [this, intervalIntegral.integral_comp_sub_left (fun y => sin (θ - y) * (1 - ra y)) θ,
      sub_zero, sub_sub_cancel]
  qR := by
    intro t ht
    rw [S.qL (θ - t) (mem_Icc_refl ht)]
    have : ∫ r in t..θ, sin (θ - r) * (1 - rb (θ - r)) =
        ∫ r in t..θ, (fun y => sin y * (1 - rb y)) (θ - r) := rfl
    rw [this, intervalIntegral.integral_comp_sub_left (fun y => sin y * (1 - rb y)) θ,
      sub_self]
  startL := fun t ht hq => S.startR (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hq
  startR := fun t ht hq => S.startL (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hq

end ArmSys

end AngledSofa.Obtuse.PatternI.P2086
