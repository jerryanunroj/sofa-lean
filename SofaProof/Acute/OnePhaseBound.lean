import SofaProof.Acute.Interfaces
import SofaProof.Acute.SupportArea

/-!
# The upper bound `Q(K) ≤ A₁(θ)` (Theorem 8.1.2(a))

For a θ-cap `K` (full turn, `ω = θ`) with support data `a = h_K ∘ α`, `b = h_K ∘ β`, the inner
corner is `q_K = (a − 1) u_α + κ_α v_α` with `κ_α = ((b − 1) − c (a − 1))/s` (equation (8.3);
`innerC_eq_frame`). Where `a` and `b` are differentiable (almost everywhere, by Rademacher's
theorem), `q_K' = (a' − κ_α) u_α + (a − 1 + κ_α') v_α`, so that
`q_K × q_K' = (a − 1)² + (a − 1) κ_α' − κ_α a' + κ_α²` (`cross_innerC_deriv`). With the area
formula of Lemma 8.3.2 (`IsCapθ.volume_toReal_eq`) this identifies `Q(K)` with the functional
(8.5) in support data, `Q(K) = Φ(a, b)` (`Qone_eq_Phi`). The bound is then Theorem 8.4.5(a)
(`Fn.Phi_le`), whose proof (in `SofaProof/Acute/Functional.lean`) is the exact identity
`Φ(a, b) = A₁(θ) − ½ ∫ (f_L² + m_L²)` around the explicit stationary data of
Propositions 8.4.1–8.4.3.

The stationary data need not be realized by a cap for this inequality; the realization part of
Proposition 8.4.1, the uniqueness in Lemma 8.4.4 and Theorem 8.4.5(b) are not used here.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-- **Equation (8.3)**: `q_K(t) = (a − 1) u_α + κ_α v_α`. -/
theorem innerC_eq_frame (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (t : ℝ) :
    innerC θ K t = (suppA θ K t - 1) • u (al θ t) +
      Fn.kapA θ (suppA θ K t) (suppB K t) • v (al θ t) := by
  refine eq_of_inner_u_eq_two (a := al θ t) (b := be t)
    (by rw [show be t - al θ t = θ by simp only [al, be]; ring]; exact hs) ?_ ?_
  · rw [inner_innerC_u_al hs hc, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_u_u, inner_v_u]
    simp [suppA]
  · rw [inner_innerC_u_be hs hc, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_u_al_u_be, inner_v_al_u_be]
    simp only [Fn.kapA, suppA, suppB]
    field_simp
    ring

/-- The derivative of the inner corner where `a` and `b` are differentiable. -/
theorem hasDerivAt_innerC (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) {t : ℝ}
    (ha : DifferentiableAt ℝ (suppA θ K) t) (hb : DifferentiableAt ℝ (suppB K) t) :
    HasDerivAt (innerC θ K)
      ((deriv (suppA θ K) t - Fn.kapA θ (suppA θ K t) (suppB K t)) • u (al θ t) +
        (suppA θ K t - 1 + (deriv (suppB K) t - cos θ * deriv (suppA θ K) t) / sin θ) •
          v (al θ t)) t := by
  have e : innerC θ K = fun s => (suppA θ K s - 1) • u (al θ s) +
      Fn.kapA θ (suppA θ K s) (suppB K s) • v (al θ s) :=
    funext fun s => innerC_eq_frame hs hc s
  rw [e]
  have hu : HasDerivAt (fun s => u (al θ s)) (v (al θ t)) t :=
    (hasDerivAt_u (al θ t)).comp_add_const t (π / 2 - θ)
  have hv : HasDerivAt (fun s => v (al θ s)) (-u (al θ t)) t :=
    (hasDerivAt_v (al θ t)).comp_add_const t (π / 2 - θ)
  have hA := (ha.hasDerivAt.sub_const 1).smul hu
  have hk : HasDerivAt (fun s => Fn.kapA θ (suppA θ K s) (suppB K s))
      ((deriv (suppB K) t - cos θ * deriv (suppA θ K) t) / sin θ) t := by
    have := ((hb.hasDerivAt.sub_const 1).sub
      ((ha.hasDerivAt.sub_const 1).const_mul (cos θ))).div_const (sin θ)
    exact this
  refine (hA.add (hk.smul hv)).congr_deriv ?_
  module

/-- `q_K × q_K' = (a − 1)² + (a − 1) κ_α' − κ_α a' + κ_α²` where `a`, `b` are differentiable. -/
theorem cross_innerC_deriv (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) {t : ℝ}
    (ha : DifferentiableAt ℝ (suppA θ K) t) (hb : DifferentiableAt ℝ (suppB K) t) :
    cross (innerC θ K t) (deriv (innerC θ K) t) =
      Fn.crossX θ (suppA θ K t) (suppB K t) (deriv (suppA θ K) t) (deriv (suppB K) t) := by
  rw [(hasDerivAt_innerC hs hc ha hb).deriv, innerC_eq_frame hs hc t]
  have : ∀ p q : ℝ², cross p q = Sofa.cross p q := fun _ _ => rfl
  rw [this, cross_frame]
  simp only [Fn.crossX]
  ring

/-- `J(q_K) = ½ ∫_0^θ q × q'` in support data. -/
theorem curveJ_innerC_eq (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (hKc : IsCompact K)
    (hne : K.Nonempty) :
    curveJ (innerC θ K) 0 θ = (1 / 2) * ∫ t in (0 : ℝ)..θ,
      Fn.crossX θ (suppA θ K t) (suppB K t) (deriv (suppA θ K) t) (deriv (suppB K) t) := by
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hKc hne
  unfold curveJ
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hLa.ae_differentiableAt, hLb.ae_differentiableAt] with t hta htb _
  exact cross_innerC_deriv hs hc hta htb

/-- **`Q(K) = Φ(a, b)`**: the one-phase functional of Definition 8.1.1 is the functional (8.5)
of the support data (Section 8.3, `ω = θ`). -/
theorem Qone_eq_Phi (hθ0 : 0 < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ θ K) :
    Qone θ θ K = Fn.Phi θ (suppA θ K) (suppB K) := by
  have hst := setup_self hθ0 hθ1.le
  have hs : sin θ ≠ 0 := hst.sin_pos.ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
  have hKc := hK.isCompact
  have hne := hK.nonempty
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hKc hne
  have hca := hLa.continuous
  have hcb := hLb.continuous
  have hda : ∀ t ∈ Icc (0 : ℝ) θ, |deriv (suppA θ K) t| ≤ La + Lb := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hLa
    rw [Real.norm_eq_abs] at this
    have := Lb.2; linarith
  have hdb : ∀ t ∈ Icc (0 : ℝ) θ, |deriv (suppB K) t| ≤ La + Lb := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hLb
    rw [Real.norm_eq_abs] at this
    have := La.2; linarith
  have hz : ∀ t ∈ Icc (0 : ℝ) θ, |(fun _ : ℝ => (0 : ℝ)) t| ≤ La + Lb := fun t _ => by
    simp only [abs_zero]; positivity
  have hI1 : IntervalIntegrable (fun t => suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
      suppB K t ^ 2 - deriv (suppB K) t ^ 2) volume 0 θ :=
    Fn.intervalIntegrable_of_bdd hθ0.le
      (fun p : ℝ × ℝ × ℝ × ℝ => suppA θ K p.1 ^ 2 - p.2.1 ^ 2 + suppB K p.1 ^ 2 - p.2.2.1 ^ 2)
      (by fun_prop) (measurable_deriv _) (measurable_deriv _) measurable_const _ hda hdb hz
  have hI2 : IntervalIntegrable (fun t => Fn.crossX θ (suppA θ K t) (suppB K t)
      (deriv (suppA θ K) t) (deriv (suppB K) t)) volume 0 θ :=
    Fn.intervalIntegrable_of_bdd hθ0.le
      (fun p : ℝ × ℝ × ℝ × ℝ => Fn.crossX θ (suppA θ K p.1) (suppB K p.1) p.2.1 p.2.2.1)
      (by unfold Fn.crossX Fn.kapA; fun_prop) (measurable_deriv _) (measurable_deriv _)
      measurable_const _ hda hdb hz
  rw [Qone, hK.volume_toReal_eq hθ0 hθ1, curveJ_innerC_eq hs hc hKc hne, Fn.Phi]
  have : ∫ t in (0 : ℝ)..θ, Fn.lagr θ (suppA θ K t) (suppB K t) (deriv (suppA θ K) t)
      (deriv (suppB K) t) = (∫ t in (0 : ℝ)..θ, (suppA θ K t ^ 2 - deriv (suppA θ K) t ^ 2 +
        suppB K t ^ 2 - deriv (suppB K) t ^ 2)) - ∫ t in (0 : ℝ)..θ,
        Fn.crossX θ (suppA θ K t) (suppB K t) (deriv (suppA θ K) t) (deriv (suppB K) t) := by
    rw [← intervalIntegral.integral_sub hI1 hI2]
    rfl
  rw [this]
  ring

/-- **Theorem 8.1.2(a)**: for `θ ∈ (0, π/2)`, every θ-cap has `Q(K) ≤ A₁(θ)`. -/
theorem thm812a : Thm812a := by
  intro θ K hθ0 hθ1 hK
  have hKc := hK.isCompact
  have hne := hK.nonempty
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hKc hne
  have ha1 : suppA θ K θ = 1 := hK.supp_end
  have hb1 : suppB K 0 = 1 := by
    simp only [suppB, be_zero]; exact hK.supp_top
  rw [Qone_eq_Phi hθ0 hθ1 hK]
  exact Fn.Phi_le hθ0 hθ1 hLa hLb ha1 hb1

end AngledSofa.Acute
