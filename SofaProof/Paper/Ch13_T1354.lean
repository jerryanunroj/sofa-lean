import SofaProof.Paper.Ch13_L1336
import SofaProof.Paper.Ch13_L1341
import SofaProof.Paper.Ch13_L1352
import SofaProof.Paper.Ch13_R1355
import SofaProof.FiveSofa.OSigma

/-!
# Theorem 13.5.4 (Five-phase validity), for every `θ ∈ (π/2, π)`

The five-phase datum of Definition 13.5.1, in both types (`gerverArmO` for `ψ ≤ θ/2` with the
junction (J_G), `obtuseTypeArm` for `ψ ≥ θ/2` with the junction (J_O)), with
`0 < φ < ψ < θ - φ` and the matching equations (R, I). Under (P0)-(P4) as printed (with (P1)
in the two-part form "this means" of the statement), we prove:

* `(f; φ, ψ)` is a balanced datum (Lemma 13.5.2);
* (13.17): `F, G > 0` on `[φ, θ - φ]` and `F(ψ) < 1 < G(φ)`;
* (13.18): `1/2 ≤ ρ_β < 1` on `[0, ψ]`, `ρ_β = F > 0` on `(ψ, θ - φ]`, and `ρ_β ≥ 0` on
  `[0, θ]`;
* (13.19): `G ≥ G_min > 0` on phase I;
* `ℓ > 0`;
* (N1): `Σ` is a simple arc (`SimpleArc`: each piece injective, consecutive pieces meeting only
  at their junction, the two tails disjoint), and the core and the tails lie in the rectangle
  `(x₀ - ℓ, x₀ + ℓ) × (0, 1)` (the clauses of `Concl` from Lemma 13.3.6), where
  `x₀ = q₁(θ/2)`;
* (N2): `Σ` meets no open wedge `W(t)`, for every `t ∈ [0, θ]`;
* (13.20): `q₂ > 0` on `(0, θ)`.

The main results are `theorem_13_5_4_gerver` and `theorem_13_5_4_obtuse`. In the obtuse type,
(P2) is void because `ψ ≥ θ/2`, so it is not a hypothesis.

**The last sentence** of the printed theorem ("So the set `S` of Definition 13.3.4 is a
pattern-I moving sofa, of area `∫₀^θ ρ_β (1 + cos t) dt`") is proved in `Ch13_T1354Sofa.lean`
(`theorem_13_5_4_gerver_sofa`, `theorem_13_5_4_obtuse_sofa`), by Proposition 13.3.5
(`Ch13_P1335Main.lean`) applied to the conclusions above.
-/

noncomputable section

namespace AngledSofa.Ch13.T1354

open Real Set MeasureTheory Filter Topology FiveSofa ObtuseMono

variable {θ φ ψ lam : ℝ} {f : ℝ → ℝ}

/-- The printed hypotheses of Theorem 13.5.4, for an arm `f` whose first phase is `(f_I, g_I)`
with constant `λ`, and which is a balanced datum by Lemma 13.5.2. -/
structure Hyp (θ φ ψ lam : ℝ) (f : ℝ → ℝ) : Prop where
  hθ0 : π / 2 < θ
  hθ1 : θ < π
  hφ : 0 < φ
  hφψ : φ < ψ
  hψχ : ψ < θ - φ
  D : BalancedDatum θ f (armRHS θ φ ψ f) φ ψ (breaks θ φ ψ)
  ode : ∀ t ∉ breaks θ φ ψ, HasDerivAt f (armRHS θ φ ψ f t) t
  matching : innerCorner θ f φ = tailB θ f (θ - ψ)
  dF2 : ∀ t ∈ Ioo φ (θ - ψ), HasDerivAt (Fa θ f) ((cos θ * Fa θ f t + 1) / sin θ) t
  dF4 : ∀ t ∈ Ioo (θ - ψ) (θ - φ),
    HasDerivAt (Fa θ f) (((1 + Ga θ f t) / 2 + cos θ * Fa θ f t) / sin θ) t
  phI : ∀ x ∈ Icc 0 φ, f x = fI θ lam x
  phV : ∀ x ∈ Icc 0 φ, f (θ - x) = gI θ lam x
  hR : ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * cos (t - φ) = sin θ * Fa θ f φ
  hI : ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * sin (t - φ) = 0
  P0 : φ + 2 * (θ - ψ - φ) ≤ π
  P1a : ∀ t ∈ Icc φ (θ - ψ), 0 < cos θ * Fa θ f t + 1
  P1b : ∀ t ∈ Icc (θ - ψ) (θ - φ), 0 < 1 + Ga θ f t + 2 * cos θ * Fa θ f t
  P2 : ψ < θ / 2 → 1 / 2 ≤ Fa θ f ψ ∧ Fa θ f (θ / 2) < 1
  P3 : Ga θ f φ - 1 < sin θ * min (Ga θ f 0) (Ga θ f φ)
  P4 : Ga θ f φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ

/-- **The conclusions of Theorem 13.5.4** for the arm `f` with cuts `φ < ψ`, other than the
final assembly (Proposition 13.3.5): (13.17); (13.18), in particular `ρ_β ≥ 0`; (13.19);
`ℓ > 0` and the rectangle clauses of (N1) (Lemma 13.3.6); (N2) for the `D`-tail, the core and the
`B`-tail; and (13.20). -/
def Concl (θ φ ψ : ℝ) (f : ℝ → ℝ) : Prop :=
    -- (13.17)
    ((∀ t ∈ Icc φ (θ - φ), 0 < Fa θ f t ∧ 0 < Ga θ f t) ∧ Fa θ f ψ < 1 ∧ 1 < Ga θ f φ) ∧
    -- (13.18), in particular `ρ_β ≥ 0`
    ((∀ t ∈ Icc 0 ψ, 1 / 2 ≤ rhoB θ φ ψ f t ∧ rhoB θ φ ψ f t < 1) ∧
      (∀ t ∈ Ioc ψ (θ - φ), rhoB θ φ ψ f t = Fa θ f t ∧ 0 < Fa θ f t) ∧
      (∀ t ∈ Icc 0 θ, 0 ≤ rhoB θ φ ψ f t)) ∧
    -- (13.19)
    (0 < min (Ga θ f 0) (Ga θ f φ) ∧ ∀ x ∈ Icc 0 φ, min (Ga θ f 0) (Ga θ f φ) ≤ Ga θ f x) ∧
    -- `ℓ > 0` and the rectangle of (N1) (Lemma 13.3.6 with `C = G(φ)`)
    (0 < ∫ t in (0 : ℝ)..θ, rhoBeta θ f (armRHS θ φ ψ f) t * cos t ∧
      (∀ t ∈ Icc φ (θ - φ), Q1 θ f t ∈ Ioo (Q1 θ f (θ / 2) -
          ∫ t in (0 : ℝ)..θ, rhoBeta θ f (armRHS θ φ ψ f) t * cos t)
          (Q1 θ f (θ / 2) + ∫ t in (0 : ℝ)..θ, rhoBeta θ f (armRHS θ φ ψ f) t * cos t) ∧
        Q2 θ f t ∈ Ioo 0 1) ∧
      StrictMonoOn (ED2 θ f) (Icc 0 ψ) ∧
      (∀ t ∈ Ioc 0 ψ, ED1 θ f t ∈ Ioo (Q1 θ f (θ / 2) -
          ∫ t in (0 : ℝ)..θ, rhoBeta θ f (armRHS θ φ ψ f) t * cos t) (Q1 θ f (θ / 2)) ∧
        ED2 θ f t ∈ Ioo 0 1) ∧
      (∀ t, EB1 θ f (θ - t) = 2 * Q1 θ f (θ / 2) - ED1 θ f t ∧
        EB2 θ f (θ - t) = ED2 θ f t)) ∧
    -- (N2): `Σ` meets no wedge
    (∀ t ∈ Icc 0 θ, (∀ x ∈ Icc 0 ψ, ¬ InWedge θ f t (ED1 θ f x) (ED2 θ f x)) ∧
      (∀ x ∈ Icc φ (θ - φ), ¬ InWedge θ f t (Q1 θ f x) (Q2 θ f x)) ∧
      (∀ x ∈ Icc (θ - ψ) θ, ¬ InWedge θ f t (EB1 θ f x) (EB2 θ f x))) ∧
    -- (13.20)
    (∀ t ∈ Ioo 0 θ, 0 < Q2 θ f t)

/-- **(N1), simplicity**: `Σ = E_D([0, ψ]) ∪ q([φ, θ - φ]) ∪ E_B([θ - ψ, θ])` is a simple
arc. Each of the three pieces is injective, consecutive pieces meet only at their common end
(`E_D(ψ) = q(θ - φ)` and `E_B(θ - ψ) = q(φ)`), and the two tails are disjoint. -/
def SimpleArc (θ φ ψ : ℝ) (f : ℝ → ℝ) : Prop :=
  InjOn (fun x => (ED1 θ f x, ED2 θ f x)) (Icc 0 ψ) ∧
  InjOn (fun x => (Q1 θ f x, Q2 θ f x)) (Icc φ (θ - φ)) ∧
  InjOn (fun x => (EB1 θ f x, EB2 θ f x)) (Icc (θ - ψ) θ) ∧
  (ED1 θ f ψ, ED2 θ f ψ) = (Q1 θ f (θ - φ), Q2 θ f (θ - φ)) ∧
  (EB1 θ f (θ - ψ), EB2 θ f (θ - ψ)) = (Q1 θ f φ, Q2 θ f φ) ∧
  (∀ x ∈ Icc 0 ψ, ∀ t ∈ Icc φ (θ - φ),
    (ED1 θ f x, ED2 θ f x) = (Q1 θ f t, Q2 θ f t) → x = ψ ∧ t = θ - φ) ∧
  (∀ x ∈ Icc (θ - ψ) θ, ∀ t ∈ Icc φ (θ - φ),
    (EB1 θ f x, EB2 θ f x) = (Q1 θ f t, Q2 θ f t) → x = θ - ψ ∧ t = φ) ∧
  (∀ x ∈ Icc 0 ψ, ∀ y ∈ Icc (θ - ψ) θ, (ED1 θ f x, ED2 θ f x) ≠ (EB1 θ f y, EB2 θ f y))

namespace Hyp

variable (H : Hyp θ φ ψ lam f)
include H

theorem hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, H.hθ0]) H.hθ1

theorem hf : Continuous f := H.D.hf

/-- (P1) gives `F' > 0` off the breaks, hence `F` increases strictly on `[φ, θ - φ]`. -/
theorem F_strictMonoOn : StrictMonoOn (Fa θ f) (Icc φ (θ - φ)) := by
  have hc : Continuous (Fa θ f) := continuous_Fa H.hf
  have h1 : StrictMonoOn (Fa θ f) (Icc φ (θ - ψ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(H.dF2 t ht).deriv]
    exact div_pos (H.P1a t (Ioo_subset_Icc_self ht)) H.hs
  have h2 : StrictMonoOn (Fa θ f) (Icc (θ - ψ) (θ - φ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(H.dF4 t ht).deriv]
    have := H.P1b t (Ioo_subset_Icc_self ht)
    exact div_pos (by linarith) H.hs
  have hT : φ < θ - ψ := by linarith [H.hψχ]
  have hT' : θ - ψ < θ - φ := by linarith [H.hφψ]
  intro x hx y hy hxy
  rcases le_total y (θ - ψ) with hyT | hyT
  · exact h1 ⟨hx.1, hxy.le.trans hyT⟩ ⟨hy.1, hyT⟩ hxy
  rcases le_total (θ - ψ) x with hxT | hxT
  · exact h2 ⟨hxT, hx.2⟩ ⟨hxT.trans hxy.le, hy.2⟩ hxy
  · rcases eq_or_lt_of_le hyT with e | e
    · rw [← e]; exact h1 ⟨hx.1, hxT⟩ ⟨hT.le, le_rfl⟩ (e ▸ hxy)
    · exact (h1.monotoneOn ⟨hx.1, hxT⟩ ⟨hT.le, le_rfl⟩ hxT).trans_lt
        (h2 ⟨le_rfl, hT'.le⟩ ⟨hyT, hy.2⟩ e)

/-- Remark 13.5.5(ii) / (13.17): `F(φ) > 0`, `F(ψ) < 1`, `G(φ) > 1`. -/
theorem signs : 0 < Fa θ f φ ∧ Fa θ f ψ < 1 ∧ 1 < Ga θ f φ := by
  have hI' : ∫ r in φ..θ - ψ, (1 - Ga θ f r) * sin (r - φ) = 0 := by
    have e : ∀ r, (1 - Ga θ f r) * sin (r - φ) = -((Ga θ f r - 1) * sin (r - φ)) :=
      fun r => by ring
    simp only [e, intervalIntegral.integral_neg, H.hI, neg_zero]
  have hR' : ∫ r in φ..θ - ψ, (1 - Ga θ f r) * cos (r - φ) = -(f φ - tan (θ / 2)) := by
    have e : ∀ r, (1 - Ga θ f r) * cos (r - φ) = -((Ga θ f r - 1) * cos (r - φ)) :=
      fun r => by ring
    simp only [e, intervalIntegral.integral_neg, H.hR, Fa]
    field_simp [H.hs.ne']
  obtain ⟨a, b, c, -⟩ := Paper.R1355.remark1355 (by linarith [pi_pos, H.hθ0]) H.hθ1 H.hφ
    H.hφψ H.hψχ H.hf hI' hR' H.P0 H.F_strictMonoOn
  exact ⟨a, b, c⟩

/-- The setting `OSetup` of the clearance lemmas. -/
theorem oSetup : OSetup θ φ ψ f where
  h0 := by linarith [pi_pos, H.hθ0]
  hπ := H.hθ1
  hφ := H.hφ
  hφψ := H.hφψ
  hψχ := H.hψχ
  hf := H.hf
  ode := H.ode
  matching := H.matching
  G_anti := fun x hx y hy hxy => H.F_strictMonoOn ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  F_pos := H.signs.1
  P0 := H.P0

/-- At the cut, `f_I'(φ) = 1 + G(φ) + c F(φ) > 0` by (13.17) and (P1). -/
theorem fI_deriv_pos : 0 < -sin φ / (2 * sin θ) + lam * cos φ := by
  have hφ0 : φ ∈ Icc 0 φ := ⟨H.hφ.le, le_rfl⟩
  have e1 := (ThreeSofa.hasDerivAt_fI θ lam φ).unique (hasDerivAt_fI_ode H.hs.ne' lam φ)
  rw [e1]
  have h1 : gI θ lam φ = tan (θ / 2) + sin θ * Ga θ f φ := by
    rw [← H.phV φ hφ0, Ga]; field_simp [H.hs.ne']; ring
  have h2 : fI θ lam φ = tan (θ / 2) + sin θ * Fa θ f φ := by
    rw [← H.phI φ hφ0, Fa]; field_simp [H.hs.ne']; ring
  rw [h1, h2]
  have hτ := tau_one_add (θ := θ) H.hs.ne'
  have key : (tan (θ / 2) + sin θ * Ga θ f φ + cos θ * (tan (θ / 2) + sin θ * Fa θ f φ)) /
      sin θ - 0 = 1 + Ga θ f φ + cos θ * Fa θ f φ := by
    field_simp [H.hs.ne']; linear_combination hτ
  rw [key]
  have := H.P1a φ ⟨le_rfl, by linarith [H.hψχ]⟩
  linarith [H.signs.2.2]

/-- Lemma 13.4.1 on phase I: `f_I` increases strictly and `g_I` is strictly concave. -/
theorem phaseI : StrictMonoOn (fI θ lam) (Icc 0 φ) ∧ StrictConcaveOn ℝ (Icc 0 φ) (gI θ lam) :=
  ThreeSofa.lemma_13_4_1 H.hθ0.le H.hθ1 H.hφ H.D.hφθ H.fI_deriv_pos

/-- `F ≤ F(φ)` on phase I. -/
theorem hF : ∀ x ∈ Icc 0 φ, Fa θ f x ≤ Fa θ f φ := fun x hx => by
  have hφ0 : φ ∈ Icc 0 φ := ⟨H.hφ.le, le_rfl⟩
  rw [Fa, Fa, H.phI x hx, H.phI φ hφ0]
  exact div_le_div_of_nonneg_right (by linarith [H.phaseI.1.monotoneOn hx hφ0 hx.2]) H.hs.le

/-- `G ≥ G_min = min (G(0), G(φ))` on phase I (concavity). -/
theorem hmin : ∀ x ∈ Icc 0 φ, min (Ga θ f 0) (Ga θ f φ) ≤ Ga θ f x := fun x hx => by
  have hφ0 : φ ∈ Icc 0 φ := ⟨H.hφ.le, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc 0 φ := ⟨le_rfl, H.hφ.le⟩
  have hc := H.phaseI.2.concaveOn.min_le_of_mem_Icc h00 hφ0 hx
  have e : ∀ y ∈ Icc 0 φ, Ga θ f y = (gI θ lam y - tan (θ / 2)) / sin θ := fun y hy => by
    rw [Ga, H.phV y hy]
  rw [e x hx, e 0 h00, e φ hφ0]
  rcases le_total (gI θ lam 0) (gI θ lam φ) with h | h
  · rw [min_eq_left h] at hc
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right (by linarith) H.hs.le)
  · rw [min_eq_right h] at hc
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith) H.hs.le)

/-- (13.19): `G_min > 0`. -/
theorem Gmin_pos : 0 < min (Ga θ f 0) (Ga θ f φ) := by
  have := H.P3
  have := H.signs.2.2
  by_contra h
  push Not at h
  nlinarith [H.hs]

/-- The separation hypothesis of Lemma 10.6.3 from (P3). -/
theorem hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x := fun x hx => by
  have hG1 := H.signs.2.2
  have h1 : (Ga θ f φ - 1) * sin (ψ + x) ≤ Ga θ f φ - 1 := by
    nlinarith [sin_le_one (ψ + x)]
  have h2 := mul_le_mul_of_nonneg_left (H.hmin x hx) H.hs.le
  linarith [H.P3]

/-- `F < 1` up to the midpoint `θ/2` in either order of the cuts. -/
theorem F_half_lt_one : Fa θ f (θ / 2) < 1 := by
  rcases lt_or_ge ψ (θ / 2) with h | h
  · exact (H.P2 h).2
  · have hm : θ / 2 ∈ Icc φ (θ - φ) := ⟨H.D.hφθ.le, by linarith [H.D.hφθ]⟩
    have hψm : ψ ∈ Icc φ (θ - φ) := ⟨H.hφψ.le, H.hψχ.le⟩
    exact (H.F_strictMonoOn.monotoneOn hm hψm h).trans_lt H.signs.2.1

theorem F_pos {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) : 0 < Fa θ f t :=
  H.signs.1.trans_le (H.F_strictMonoOn.monotoneOn ⟨le_rfl, by linarith [H.D.hφθ]⟩ ht ht.1)

theorem G_pos {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) : 0 < Ga θ f t := by
  rw [Ga_eq]; exact H.F_pos ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The density table: `1/2 ≤ ρ_β < 1` on `[0, ψ]`. -/
theorem rho_head {t : ℝ} (ht : t ∈ Icc 0 ψ) : 1 / 2 ≤ rhoB θ φ ψ f t ∧ rhoB θ φ ψ f t < 1 := by
  rcases lt_or_ge t φ with h | h
  · rw [H.D.rhoB_I h]; norm_num
  · rw [H.D.rhoB_II h ht.2]
    have h1 := H.F_pos ⟨h, ht.2.trans H.hψχ.le⟩
    have h2 := (H.F_strictMonoOn.monotoneOn ⟨h, ht.2.trans H.hψχ.le⟩
      ⟨H.hφψ.le, H.hψχ.le⟩ ht.2).trans_lt H.signs.2.1
    constructor <;> linarith

/-- The conclusions `Concl` hold under the printed hypotheses. -/
theorem core : Concl θ φ ψ f := by
  have S := H.oSetup
  obtain ⟨hF0, hψ1, hG1⟩ := H.signs
  have hφχ : φ < θ - φ := by linarith [H.hφψ, H.hψχ]
  have hrho3 : ∀ t ∈ Ioc ψ (θ - φ), rhoB θ φ ψ f t = Fa θ f t ∧ 0 < Fa θ f t := fun t ht =>
    ⟨H.D.rhoB_III ht.1 ht.2, H.F_pos ⟨H.hφψ.le.trans ht.1.le, ht.2⟩⟩
  have hrho0 : ∀ t ∈ Icc 0 θ, 0 ≤ rhoB θ φ ψ f t := by
    intro t ht
    rcases le_or_gt t ψ with h | h
    · linarith [(H.rho_head ⟨ht.1, h⟩).1]
    rcases le_or_gt t (θ - φ) with h' | h'
    · exact (hrho3 t ⟨h, h'⟩).2.le |>.trans_eq (hrho3 t ⟨h, h'⟩).1.symm
    · rw [H.D.rhoB_V h']
  -- Lemma 13.3.6 with `C = G(φ)`
  have hFG : ∀ t ∈ Ioo φ (θ - φ), 0 < Fa θ f t ∧ 0 < Ga θ f t := fun t ht =>
    ⟨H.F_pos (Ioo_subset_Icc_self ht), H.G_pos (Ioo_subset_Icc_self ht)⟩
  have hGF : ∀ t ∈ Icc φ (θ / 2), Fa θ f t ≤ Ga θ f t := fun t ht => by
    rw [Ga_eq]
    exact H.F_strictMonoOn.monotoneOn ⟨ht.1, by linarith [ht.2]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith [ht.2])
  have hρ : ∀ᵐ t, t ∈ Ioo 0 (max ψ (θ / 2)) →
      1 / 2 ≤ rhoB θ φ ψ f t ∧ rhoB θ φ ψ f t < 1 := by
    refine Eventually.of_forall fun t ht => ?_
    rcases le_or_gt t ψ with h | h
    · exact H.rho_head ⟨ht.1.le, h⟩
    · have hψm : ψ < θ / 2 := by
        by_contra hc; push Not at hc
        rw [max_eq_left hc] at ht; linarith [ht.2]
      rw [max_eq_right hψm.le] at ht
      have htχ : t ≤ θ - φ := by linarith [ht.2, H.D.hφθ]
      rw [H.D.rhoB_III h htχ]
      have hP2 := H.P2 hψm
      have h1 := H.F_strictMonoOn.monotoneOn ⟨H.hφψ.le, H.hψχ.le⟩ ⟨H.hφψ.le.trans h.le, htχ⟩ h.le
      have h2 := H.F_strictMonoOn.monotoneOn ⟨H.hφψ.le.trans h.le, htχ⟩
        ⟨H.D.hφθ.le, by linarith [H.D.hφθ]⟩ ht.2.le
      constructor <;> linarith [hP2.1, hP2.2]
  have hC : ∀ᵐ t, t ∈ Ioo 0 (θ - φ) → rhoB θ φ ψ f t ≤ Ga θ f φ := by
    refine Eventually.of_forall fun t ht => ?_
    rcases le_or_gt t ψ with h | h
    · linarith [(H.rho_head ⟨ht.1.le, h⟩).2]
    · rw [H.D.rhoB_III h ht.2.le, Ga_eq]
      exact H.F_strictMonoOn.monotoneOn ⟨H.hφψ.le.trans h.le, ht.2.le⟩ ⟨hφχ.le, le_rfl⟩ ht.2.le
  have R := H.D.lemma_13_3_6 hFG hGF H.F_half_lt_one hρ hC H.P4
  obtain ⟨hℓ, hcore, hED2, htail, hrefl⟩ := R
  -- (N2)
  have hN2 : ∀ t ∈ Icc 0 θ, (∀ x ∈ Icc 0 ψ, ¬ InWedge θ f t (ED1 θ f x) (ED2 θ f x)) ∧
      (∀ x ∈ Icc φ (θ - φ), ¬ InWedge θ f t (Q1 θ f x) (Q2 θ f x)) ∧
      (∀ x ∈ Icc (θ - ψ) θ, ¬ InWedge θ f t (EB1 θ f x) (EB2 θ f x)) := fun t ht =>
    ⟨fun x hx => S.clearD H.hF H.hG x hx t ht, fun x hx => S.not_inWedge_Q hx ht,
      fun x hx => S.not_inWedge_EB H.hF H.hG hx ht⟩
  -- (13.20)
  have hQI : ∀ t ∈ Ioo 0 φ, 0 < Q2 θ f t := by
    intro t ht
    have e := Q2_sub_ED2 (f := f) H.hs.ne' t
    have h1 := (htail t ⟨ht.1, ht.2.le.trans H.hφψ.le⟩).2.1
    have h2 := H.Gmin_pos.trans_le (H.hmin t ⟨ht.1.le, ht.2.le⟩)
    have hφθ : φ < θ / 2 := H.D.hφθ
    have hθπ : θ < π := H.hθ1
    have htπ : t < π := by linarith [ht.2, pi_pos]
    have h3 := sin_pos_of_pos_of_lt_pi ht.1 htπ
    have := mul_pos (mul_pos H.hs h2) h3
    linarith
  have hQ : ∀ t ∈ Ioo 0 θ, 0 < Q2 θ f t := by
    intro t ht
    rcases lt_or_ge t φ with h | h
    · exact hQI t ⟨ht.1, h⟩
    rcases le_or_gt t (θ - φ) with h' | h'
    · exact (hcore t ⟨h, h'⟩).2.1
    · rw [← Q2_sub H.hs.ne' H.hf t]
      exact hQI _ ⟨by linarith [ht.2], by linarith⟩
  exact ⟨⟨fun t ht => ⟨H.F_pos ht, H.G_pos ht⟩, hψ1, hG1⟩,
    ⟨fun t ht => H.rho_head ht, hrho3, hrho0⟩, ⟨H.Gmin_pos, H.hmin⟩,
    ⟨hℓ, hcore, hED2, htail, hrefl⟩, hN2, hQ⟩

/-- `q₂` increases strictly on `[φ, θ/2]`: `q₂' = G sin (θ - t) - F sin t > 0`. -/
theorem Q2_strictMonoOn_core : StrictMonoOn (Q2 θ f) (Icc φ (θ / 2)) := by
  have S := H.oSetup
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_Q2 H.hf).continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_Q2 H.hs.ne' H.hf t).deriv]
  have htc : t ∈ Icc φ (θ - φ) := ⟨ht.1.le, by linarith [ht.2, H.D.hφθ]⟩
  have hF := H.F_pos htc
  have hGF : Fa θ f t ≤ Ga θ f t := by
    rw [Ga_eq]
    exact H.F_strictMonoOn.monotoneOn htc ⟨by linarith [ht.2, H.D.hφθ], by linarith [ht.1]⟩
      (by linarith [ht.2])
  have hlt := S.sin_lt_sin_sub ⟨H.hφ.trans ht.1, ht.2⟩
  have hs0 := sin_pos_of_pos_of_lt_pi (H.hφ.trans ht.1) (by linarith [ht.2, S.m_lt, pi_pos])
  nlinarith [mul_le_mul_of_nonneg_right hGF (hs0.trans hlt).le, mul_lt_mul_of_pos_left hlt hF]

/-- **(N1), simplicity of `Σ`.** -/
theorem simpleArc : SimpleArc θ φ ψ f := by
  have S := H.oSetup
  have hP2b := H.F_half_lt_one
  have hφm : φ < θ / 2 := H.D.hφθ
  have hM := S.Q1_half
  have hED2 := (H.core).2.2.2.1.2.2.1
  have hrefl := (H.core).2.2.2.1.2.2.2.2
  have hmono := H.Q2_strictMonoOn_core
  have hanti : StrictAntiOn (Q2 θ f) (Icc (θ / 2) (θ - φ)) := fun x hx y hy hxy => by
    rw [← Q2_sub H.hs.ne' H.hf x, ← Q2_sub H.hs.ne' H.hf y]
    exact hmono ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (by linarith)
  -- the side of the axis on which `q(t)` lies
  have hside : ∀ t ∈ Icc φ (θ - φ), (t < θ / 2 → Mid θ f / 2 < Q1 θ f t) ∧
      (θ / 2 < t → Q1 θ f t < Mid θ f / 2) := fun t ht => by
    refine ⟨fun h => ?_, fun h => S.sideQ hP2b t ⟨h, ht.2⟩⟩
    have := S.sideQ hP2b (θ - t) ⟨by linarith, by linarith [ht.1]⟩
    rw [Q1_sub H.hs.ne' H.hf] at this
    linarith
  -- injectivity of the core
  have hQinj : InjOn (fun x => (Q1 θ f x, Q2 θ f x)) (Icc φ (θ - φ)) := by
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    all_goals first
      | (rcases lt_trichotomy x (θ / 2) with a | a | a <;>
          rcases lt_trichotomy y (θ / 2) with b | b | b)
    all_goals first
      | (have := hmono ⟨hx.1, by linarith⟩ ⟨hy.1, by linarith⟩ hlt; linarith)
      | (have := hmono ⟨hy.1, by linarith⟩ ⟨hx.1, by linarith⟩ hlt; linarith)
      | (have := hanti ⟨by linarith, hx.2⟩ ⟨by linarith, hy.2⟩ hlt; linarith)
      | (have := hanti ⟨by linarith, hy.2⟩ ⟨by linarith, hx.2⟩ hlt; linarith)
      | (have := (hside x hx).1 (by linarith); have := (hside y hy).2 (by linarith); linarith)
      | (have := (hside y hy).1 (by linarith); have := (hside x hx).2 (by linarith); linarith)
  have hEDinj : InjOn (fun x => (ED1 θ f x, ED2 θ f x)) (Icc 0 ψ) := fun x hx y hy hxy => by
    simp only [Prod.mk.injEq] at hxy
    exact hED2.injOn hx hy hxy.2
  -- `E_D(x) = q(t)` only at the junction
  have hDQ : ∀ x ∈ Icc 0 ψ, ∀ t ∈ Icc φ (θ - φ),
      (ED1 θ f x, ED2 θ f x) = (Q1 θ f t, Q2 θ f t) → x = ψ ∧ t = θ - φ := by
    intro x hx t ht h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hD := S.sideD hP2b x hx
    have ht2 : θ / 2 < t := by
      by_contra hc; push Not at hc
      rcases eq_or_lt_of_le hc with e | e
      · rw [e, hM] at h1; linarith
      · linarith [(hside t ht).1 e]
    have hq : Q2 θ f (θ - φ) ≤ Q2 θ f t :=
      hanti.antitoneOn ⟨ht2.le, ht.2⟩ ⟨by linarith, le_rfl⟩ ht.2
    have he : ED2 θ f x ≤ ED2 θ f ψ := hED2.monotoneOn hx ⟨by linarith [hx.1, hx.2], le_rfl⟩ hx.2
    rw [S.junction2] at he
    have hx' : x = ψ := by
      by_contra hc
      have := hED2 hx ⟨by linarith [hx.1, hx.2], le_rfl⟩ (lt_of_le_of_ne hx.2 hc)
      rw [S.junction2] at this; linarith
    refine ⟨hx', ?_⟩
    by_contra hc
    have := hanti ⟨ht2.le, ht.2⟩ ⟨by linarith, le_rfl⟩ (lt_of_le_of_ne ht.2 hc)
    rw [hx', S.junction2] at h2; linarith
  -- the reflection of the tails
  have hEB : ∀ y, EB1 θ f y = Mid θ f - ED1 θ f (θ - y) ∧ EB2 θ f y = ED2 θ f (θ - y) := by
    intro y
    have := hrefl (θ - y)
    rw [sub_sub_cancel] at this
    rw [this.1, this.2, hM]; constructor <;> ring
  refine ⟨hEDinj, hQinj, ?_, ?_, ?_, hDQ, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq, (hEB x).1, (hEB x).2, (hEB y).1, (hEB y).2] at hxy
    have := hEDinj ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩
      (show (ED1 θ f (θ - x), ED2 θ f (θ - x)) = (ED1 θ f (θ - y), ED2 θ f (θ - y)) by
        rw [Prod.mk.injEq]; exact ⟨by linarith [hxy.1], hxy.2⟩)
    linarith
  · rw [S.junction1, S.junction2]
  · rw [S.match1, S.match2]
  · intro x hx t ht h
    simp only [Prod.mk.injEq, (hEB x).1, (hEB x).2] at h
    have h1 : ED1 θ f (θ - x) = Q1 θ f (θ - t) := by
      rw [Q1_sub H.hs.ne' H.hf]; linarith [h.1]
    have h2 : ED2 θ f (θ - x) = Q2 θ f (θ - t) := by rw [Q2_sub H.hs.ne' H.hf]; exact h.2
    obtain ⟨a, b⟩ := hDQ (θ - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (θ - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by rw [h1, h2])
    constructor <;> linarith
  · intro x hx y hy h
    simp only [Prod.mk.injEq, (hEB y).1] at h
    have h1 := S.sideD hP2b x hx
    have h2 := S.sideD hP2b (θ - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    linarith [h.1]

end Hyp

/-- **Theorem 13.5.4 (Five-phase validity), obtuse type** (`ψ ≥ θ/2`), for every
`θ ∈ (π/2, π)`. Let `(λ, φ, ψ)` satisfy the junction equation (J_O) and (R, I), with
`0 < φ`, `θ/2 ≤ ψ < θ - φ` (so `L = θ - ψ - φ > 0`), and assume (P0)–(P4); (P2) is void in
this type. Then `(f; φ, ψ)` is a balanced datum and the conclusions `Concl` hold: (13.17),
`ρ_β ≥ 0` with (13.18), (13.19), `ℓ > 0` with the rectangle of (N1), (N2) and (13.20). -/
theorem theorem_13_5_4_obtuse (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hφ : 0 < φ) (h1 : θ / 2 ≤ ψ)
    (h2 : ψ < θ - φ) (hJ : ObtuseFive.junctionO θ φ ψ lam)
    (hR : ∫ t in φ..(θ - ψ), (Ga θ (obtuseTypeArm θ φ ψ lam) t - 1) * cos (t - φ) =
      sin θ * Fa θ (obtuseTypeArm θ φ ψ lam) φ)
    (hI : ∫ t in φ..(θ - ψ), (Ga θ (obtuseTypeArm θ φ ψ lam) t - 1) * sin (t - φ) = 0)
    (P0 : φ + 2 * (θ - ψ - φ) ≤ π)
    (P1a : ∀ t ∈ Icc φ (θ - ψ), 0 < cos θ * Fa θ (obtuseTypeArm θ φ ψ lam) t + 1)
    (P1b : ∀ t ∈ Icc (θ - ψ) (θ - φ), 0 < 1 + Ga θ (obtuseTypeArm θ φ ψ lam) t +
      2 * cos θ * Fa θ (obtuseTypeArm θ φ ψ lam) t)
    (P3 : Ga θ (obtuseTypeArm θ φ ψ lam) φ - 1 < sin θ *
      min (Ga θ (obtuseTypeArm θ φ ψ lam) 0) (Ga θ (obtuseTypeArm θ φ ψ lam) φ))
    (P4 : Ga θ (obtuseTypeArm θ φ ψ lam) φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ) :
    BalancedDatum θ (obtuseTypeArm θ φ ψ lam) (armRHS θ φ ψ (obtuseTypeArm θ φ ψ lam)) φ ψ
        (breaks θ φ ψ) ∧
      Concl θ φ ψ (obtuseTypeArm θ φ ψ lam) ∧ SimpleArc θ φ ψ (obtuseTypeArm θ φ ψ lam) := by
  have hT : φ < θ - ψ := by linarith
  obtain ⟨D, hM, dF2, dF4⟩ := lemma_13_5_2_obtuse hθ0 hθ1 hφ h1 hT hJ hR hI
  have H : Hyp θ φ ψ lam (obtuseTypeArm θ φ ψ lam) :=
    { hθ0 := hθ0, hθ1 := hθ1, hφ := hφ, hφψ := by linarith, hψχ := h2, D := D
      ode := fun t ht => hasDerivAt_obtuseTypeArm_ode hθ0.le hθ1 hφ h1 hT hJ ht
      matching := hM, dF2 := dF2, dF4 := dF4
      phI := fun x hx => obtuseTypeArm_I hx.2
      phV := fun x hx => by
        rcases eq_or_lt_of_le hx.2 with e | e
        · rw [e, obtuseTypeArm_III hT (by linarith) (by linarith) le_rfl, sub_sub_cancel,
            gII_self]
        · rw [obtuseTypeArm_V hT (by linarith) (by linarith), sub_sub_cancel]
      hR := hR, hI := hI, P0 := P0, P1a := P1a, P1b := P1b
      P2 := fun h => absurd h (not_lt.mpr h1), P3 := P3, P4 := P4 }
  exact ⟨D, H.core, H.simpleArc⟩

/-- **Theorem 13.5.4 (Five-phase validity), Gerver type** (`ψ ≤ θ/2`), for every
`θ ∈ (π/2, π)`. Let `(λ, φ, ψ)` satisfy the junction equation (J_G) and (R, I), with
`0 < φ < ψ ≤ θ/2`, and assume (P0)–(P4). Then `(f; φ, ψ)` is a balanced datum and the
conclusions `Concl` hold. -/
theorem theorem_13_5_4_gerver (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hφ : 0 < φ) (hφψ : φ < ψ)
    (hψ : ψ ≤ θ / 2) (hJ : gII θ φ lam ψ = fMid θ φ lam (θ - ψ))
    (hR : ∫ t in φ..(θ - ψ), (Ga θ (gerverArmO θ φ ψ lam) t - 1) * cos (t - φ) =
      sin θ * Fa θ (gerverArmO θ φ ψ lam) φ)
    (hI : ∫ t in φ..(θ - ψ), (Ga θ (gerverArmO θ φ ψ lam) t - 1) * sin (t - φ) = 0)
    (P0 : φ + 2 * (θ - ψ - φ) ≤ π)
    (P1a : ∀ t ∈ Icc φ (θ - ψ), 0 < cos θ * Fa θ (gerverArmO θ φ ψ lam) t + 1)
    (P1b : ∀ t ∈ Icc (θ - ψ) (θ - φ), 0 < 1 + Ga θ (gerverArmO θ φ ψ lam) t +
      2 * cos θ * Fa θ (gerverArmO θ φ ψ lam) t)
    (P2 : ψ < θ / 2 → 1 / 2 ≤ Fa θ (gerverArmO θ φ ψ lam) ψ ∧
      Fa θ (gerverArmO θ φ ψ lam) (θ / 2) < 1)
    (P3 : Ga θ (gerverArmO θ φ ψ lam) φ - 1 < sin θ *
      min (Ga θ (gerverArmO θ φ ψ lam) 0) (Ga θ (gerverArmO θ φ ψ lam) φ))
    (P4 : Ga θ (gerverArmO θ φ ψ lam) φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ) :
    BalancedDatum θ (gerverArmO θ φ ψ lam) (armRHS θ φ ψ (gerverArmO θ φ ψ lam)) φ ψ
        (breaks θ φ ψ) ∧
      Concl θ φ ψ (gerverArmO θ φ ψ lam) ∧ SimpleArc θ φ ψ (gerverArmO θ φ ψ lam) := by
  have hθ : 0 < θ := by linarith [pi_pos]
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ hθ1).ne'
  have hT : φ < θ - ψ := by linarith
  have hT' : θ - ψ < θ - φ := by linarith
  obtain ⟨D, hM, dF2, dF4⟩ := lemma_13_5_2_gerver hθ hθ1 hφ hφψ hψ hJ hR hI
  have H : Hyp θ φ ψ lam (gerverArmO θ φ ψ lam) :=
    { hθ0 := hθ0, hθ1 := hθ1, hφ := hφ, hφψ := hφψ, hψχ := by linarith, D := D
      ode := fun t ht => hasDerivAt_gerverArmO hs hφψ hψ ht
      matching := hM, dF2 := dF2, dF4 := dF4
      phI := fun x hx => gerverArmO_I hx.2
      phV := fun x hx => by
        rcases eq_or_lt_of_le hx.2 with e | e
        · rw [e, gerverArmO_IV hT.le hT' le_rfl, sub_sub_cancel, gII_self]
        · rw [gerverArmO_V hT.le hT'.le (by linarith), sub_sub_cancel]
      hR := hR, hI := hI, P0 := P0, P1a := P1a, P1b := P1b, P2 := P2, P3 := P3, P4 := P4 }
  exact ⟨D, H.core, H.simpleArc⟩

end AngledSofa.Ch13.T1354
