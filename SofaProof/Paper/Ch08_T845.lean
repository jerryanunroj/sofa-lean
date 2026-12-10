import SofaProof.Paper.Ch08_P841Cap
import SofaProof.Paper.Ch11PartialArea
import SofaProof.Acute.Eq12Five

/-!
# Theorem 8.4.5(b) (the equality case of the one-phase identity), as printed

**Theorem 8.4.5.** Let `0 < ω ≤ θ < π/2`. (a) For every `ω`-cap `K`, with `L = (a − a*, b − b*)`,
`Q(K) = Q(K_{θ,ω}) − ½ ∫_0^ω (f_L² + m_L²) dt`. (b) For `ω = θ`, equality with `A₁(θ)` holds
exactly for the horizontal translates of `K_θ`. For `ω < θ`, only `K_{θ,ω}` attains the upper
bound.

Here `K_{θ,ω}` is the cap of Proposition 8.4.1, `cap841K θ ω` (`Ch08_P841Cap.lean`), and
`K_θ = cap841K θ θ`. Part (a) is `Acute.Fn.Phi_eq` with `Acute.Qone_eq_Phi` (full turn) and
`Acute.FnP.PhiP_eq` with `Acute.Qone_eq_PhiP` (partial turn); this file supplies the cap values
that turn the support-data identities into the printed form, and part (b).

## Main statements

* `t845_qone_cap_full`: `Q(K_θ) = A₁(θ)` (Proposition 8.4.3 for the cap `K_θ`);
* `t845_qone_cap_partial`: `Q(K_{θ,ω}) = Q*_I(θ, ω)` for `ω < θ` (Proposition 8.4.3);
* `t845_isCapθ_translate`: a horizontal translate of a θ-cap is a θ-cap;
* `thm845b_full`: **Theorem 8.4.5(b), `ω = θ`**: for every `0 < θ < π/2`, a θ-cap `K` has
  `Q(K) = A₁(θ)` if and only if `K = K_θ + (v, 0)` for some `v`; and every `K_θ + (v, 0)` is a
  θ-cap. (The conclusion of the printed statement about the caps themselves; the earlier
  `Acute.onePhaseRigid` concludes only `K ∖ N(K) = S_θ + (v, 0)` and assumes `θ ≤ φ*`.)
* `thm845b_partial`: **Theorem 8.4.5(b), `ω < θ`**: every `ω`-cap has `Q(K) ≤ Q(K_{θ,ω})`,
  with equality if and only if `K = K_{θ,ω}`.
* `thm845a_full`, `thm845a_partial`: part (a) in the printed form, with `Q(K_{θ,ω})` and the
  squares `f_L`, `m_L` of the support differences from the data of `K_{θ,ω}`.

The proofs follow the printed ones: equality forces `f_L = m_L = 0` almost everywhere. For a
partial turn `y / sin(t + ε)` is constant and `y(0) = 0` forces it to vanish, then
`x' + k x = 0` with `x(ω) = 0`, so `L = 0`. For a full turn Lemma 8.4.4 with `a = 0`,
`m = b = θ` (here `Acute.Fn.yD_eq_of_mL`, `Acute.Fn.xD_eq_of_fL`; the general lemma is
`AngledSofa.Paper.lemma844`) makes the corner displacement a constant horizontal vector.
Conversely such a translation makes both squares zero. In each case the supports determine the
cap by Definition 5.3.1.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter Topology
open AngledSofa.Acute
open scoped RealInnerProductSpace Pointwise

variable {θ ω : ℝ} {K : Set ℝ²}

/-! ## The full turn -/

/-- A θ-cap whose support data are those of `K_θ + (v, 0)` on `[0, θ]` has `Q(K) = A₁(θ)`:
both squares of Theorem 8.4.5(a) vanish. -/
theorem t845_qone_of_supports (h0 : 0 < θ) (h1 : θ < π / 2) (hK : IsCapθ θ θ K) (v : ℝ)
    (ha : ∀ t ∈ Icc 0 θ, suppA θ K t = 1 + Fn.As θ t + v * sin (θ - t))
    (hb : ∀ t ∈ Icc 0 θ, suppB K t = 1 + Fn.Bs θ t - v * sin t) :
    Qone θ θ K = A₁ θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty
  have ha1 : suppA θ K θ = 1 := hK.supp_end
  have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  rw [Qone_eq_Phi h0 h1 hK, Fn.Phi_eq h0 h1 hLa hLb ha1 hb1]
  have hz : ∫ t in (0 : ℝ)..θ, (Fn.fL θ (suppA θ K) (suppB K) t ^ 2 +
      Fn.mL θ (suppB K) t ^ 2) = 0 := by
    rw [intervalIntegral.integral_of_le h0.le]
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ θ := by rw [ae_iff]; simp
    have : (fun t => Fn.fL θ (suppA θ K) (suppB K) t ^ 2 + Fn.mL θ (suppB K) t ^ 2)
        =ᵐ[volume.restrict (Ioc 0 θ)] fun _ => (0 : ℝ) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne] with t htθ ht
      have ht' : t ∈ Ioo 0 θ := ⟨ht.1, lt_of_le_of_ne ht.2 htθ⟩
      have hst : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi ht'.1 (by linarith [ht'.2, pi_pos])).ne'
      have hnhds : Ioo 0 θ ∈ 𝓝 t := Ioo_mem_nhds ht'.1 ht'.2
      have hga : HasDerivAt (fun z => 1 + Fn.As θ z + v * sin (θ - z))
          (Fn.Asd θ t + v * (cos (θ - t) * (-1))) t :=
        ((Fn.hasDerivAt_As t).const_add 1).add
          ((((hasDerivAt_id t).const_sub θ).sin).const_mul v)
      have hgb : HasDerivAt (fun z => 1 + Fn.Bs θ z - v * sin z)
          (Fn.Bsd θ t - v * cos t) t :=
        ((Fn.hasDerivAt_Bs t).const_add 1).sub ((hasDerivAt_sin t).const_mul v)
      have hda : deriv (suppA θ K) t = Fn.Asd θ t + v * (cos (θ - t) * (-1)) :=
        (hga.congr_of_eventuallyEq (by
          filter_upwards [hnhds] with z hz using ha z (Ioo_subset_Icc_self hz))).deriv
      have hdb : deriv (suppB K) t = Fn.Bsd θ t - v * cos t :=
        (hgb.congr_of_eventuallyEq (by
          filter_upwards [hnhds] with z hz using hb z (Ioo_subset_Icc_self hz))).deriv
      have hsθt : sin θ * cos (θ - t) - cos θ * sin (θ - t) = sin t := by
        rw [← sin_sub]; ring_nf
      have hf : Fn.fL θ (suppA θ K) (suppB K) t = 0 := by
        simp only [Fn.fL, Fn.xD, Fn.yD, hda, ha t (Ioo_subset_Icc_self ht'),
          hb t (Ioo_subset_Icc_self ht')]
        field_simp
        linear_combination v * hsθt
      have hm : Fn.mL θ (suppB K) t = 0 := by
        simp only [Fn.mL, Fn.yD, hdb, hb t (Ioo_subset_Icc_self ht')]
        field_simp
        ring
      simp [hf, hm]
    rw [integral_congr_ae this]; simp
  rw [hz]
  simp only [mul_zero, sub_zero]
  rfl

/-- **Proposition 8.4.3** for the cap `K_θ`: `Q(K_θ) = A₁(θ)`. -/
theorem t845_qone_cap_full (h0 : 0 < θ) (h1 : θ < π / 2) : Qone θ θ (cap841K θ θ) = A₁ θ :=
  t845_qone_of_supports h0 h1 (cap841_isCapθ h1 h0 le_rfl) 0
    (fun t ht => by rw [suppA, (cap841_supportData_full h0 h1 ht).1]; ring)
    (fun t ht => by rw [suppB, (cap841_supportData_full h0 h1 ht).2]; ring)

/-- The support data of a horizontal translate: `h_{K + (v, 0)}(α(t)) = h_K(α(t)) + v sin(θ − t)`
and `h_{K + (v, 0)}(β(t)) = h_K(β(t)) − v sin t`. -/
theorem t845_supp_translate (hKc : IsCompact K) (hne : K.Nonempty) (v t : ℝ) :
    suppA θ ((· + !₂[v, 0]) '' K) t = suppA θ K t + v * sin (θ - t) ∧
      suppB ((· + !₂[v, 0]) '' K) t = suppB K t - v * sin t := by
  simp only [suppA, suppB, supportFn_translate hKc hne, inner_u_al, inner_u_be]
  constructor
  · simp
  · simp; ring

/-- A horizontal translate of a θ-cap is a θ-cap. -/
theorem t845_isCapθ_translate (hK : IsCapθ θ θ K) (v : ℝ) :
    IsCapθ θ θ ((· + !₂[v, 0]) '' K) := by
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hi : ∀ φ, supportFn ((· + !₂[v, 0]) '' K) φ = supportFn K φ + v * cos φ := by
    intro φ
    rw [supportFn_translate hKc hne]
    simp [Sofa.u, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    ring
  have hal : al θ θ = π / 2 := by simp only [al]; ring
  have h3 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  refine ⟨?_, hKc.image (continuous_add_const _), hne.image _, ?_, ?_, ?_, ?_, ?_⟩
  · have := hK.convex.translate (!₂[v, 0])
    have e : (· + !₂[v, 0]) '' K = !₂[v, 0] +ᵥ K := by
      ext p
      simp only [mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, add_comm _ _⟩
    rw [e]; exact this
  · rw [hi, hK.supp_end, hal, cos_pi_div_two]; ring
  · rw [hi, hK.supp_top, cos_pi_div_two]; ring
  · rw [hi, hK.supp_end_pi, hal, show π / 2 + π = 3 * π / 2 by ring, h3]; ring
  · rw [hi, hK.supp_floor, h3]; ring
  · ext p
    simp only [mem_iInter₂, hpLe, mem_ofPred_eq, hi]
    rw [Set.image_add_right, mem_preimage, hK.mem_iff]
    refine forall₂_congr fun φ _ => ?_
    have : ⟪p + -!₂[v, 0], u φ⟫ = ⟪p, u φ⟫ - v * cos φ := by
      rw [inner_add_left, inner_neg_left]
      simp [Sofa.u, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
      ring
    rw [this]
    constructor <;> intro h <;> linarith

/-- **Theorem 8.4.5(b), full turn `ω = θ`**, as printed: for `0 < θ < π/2`, equality
`Q(K) = A₁(θ)` holds exactly for the horizontal translates of `K_θ`: a θ-cap `K` has
`Q(K) = A₁(θ)` if and only if `K = K_θ + (v, 0)` for some `v ∈ ℝ`; and every such translate is a
θ-cap. -/
theorem thm845b_full (h0 : 0 < θ) (h1 : θ < π / 2) :
    (∀ v : ℝ, IsCapθ θ θ ((· + !₂[v, 0]) '' cap841K θ θ)) ∧
    ∀ K : Set ℝ², IsCapθ θ θ K →
      (Qone θ θ K = A₁ θ ↔ ∃ v : ℝ, K = (· + !₂[v, 0]) '' cap841K θ θ) := by
  have hKθ := cap841_isCapθ h1 h0 le_rfl
  refine ⟨t845_isCapθ_translate hKθ, fun K hK => ⟨fun hQ => ?_, ?_⟩⟩
  · have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
    obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
    obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty
    have ha1 : suppA θ K θ = 1 := hK.supp_end
    have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
    rw [Qone_eq_Phi h0 h1 hK] at hQ
    have hsq := Fn.squares_ae_zero h0 h1 hLa hLb ha1 hb1 hQ
    set C := Fn.yD θ (suppB K) θ / sin θ
    have hy := Fn.yD_eq_of_mL h0 h1 hLb hb1 (hsq.mono fun t ht ht' => (ht ht').2)
    have hy' : ∀ t ∈ Icc 0 θ, Fn.yD θ (suppB K) t = C * sin t := hy
    have hx := Fn.xD_eq_of_fL h0 h1 hLa ha1 C hy (hsq.mono fun t ht ht' => (ht ht').1)
    clear_value C
    refine ⟨-C, hK.eq_image_add_of_supports hKθ (-C) (fun t ht => ?_) (fun t ht => ?_)⟩
    · have e := hx t ht
      have e2 := (cap841_supportData_full h0 h1 ht).1
      simp only [Fn.xD] at e
      simp only [suppA] at e ⊢
      rw [e2]; linarith
    · have e := hy' t ht
      have e2 := (cap841_supportData_full h0 h1 ht).2
      simp only [Fn.yD] at e
      simp only [suppB] at e ⊢
      rw [e2]; linarith
  · rintro ⟨v, rfl⟩
    refine t845_qone_of_supports h0 h1 hK v (fun t ht => ?_) (fun t ht => ?_)
    · rw [(t845_supp_translate (θ := θ) hKθ.isCompact hKθ.nonempty v t).1, suppA,
        (cap841_supportData_full h0 h1 ht).1]
    · rw [(t845_supp_translate (θ := θ) hKθ.isCompact hKθ.nonempty v t).2, suppB,
        (cap841_supportData_full h0 h1 ht).2]

/-- **Theorem 8.4.5(a), full turn**, in the printed form: for every θ-cap `K`,
`Q(K) = Q(K_θ) − ½ ∫_0^θ (f_L² + m_L²) dt`, where `L = (a − a*, b − b*)` is the difference of
the support data of `K` and of `K_θ` (`Acute.Fn.fL`, `Acute.Fn.mL`). -/
theorem thm845a_full (h0 : 0 < θ) (h1 : θ < π / 2) (hK : IsCapθ θ θ K) :
    Qone θ θ K = Qone θ θ (cap841K θ θ) - (1 / 2) * ∫ t in (0 : ℝ)..θ,
      (Fn.fL θ (suppA θ K) (suppB K) t ^ 2 + Fn.mL θ (suppB K) t ^ 2) := by
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty
  have ha1 : suppA θ K θ = 1 := hK.supp_end
  have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  rw [t845_qone_cap_full h0 h1, Qone_eq_Phi h0 h1 hK, Fn.Phi_eq h0 h1 hLa hLb ha1 hb1]
  rfl

/-! ## The partial turn -/

/-- Two `ω`-caps with the same support values on the arcs of normals `α([0, ω])`, `β([0, ω])`
are equal (Definition 5.3.1). -/
theorem t845_eq_of_supports {K' : Set ℝ²} (hK : IsCapθ θ ω K) (hK' : IsCapθ θ ω K')
    (ha : ∀ t ∈ Icc 0 ω, suppA θ K t = suppA θ K' t)
    (hb : ∀ t ∈ Icc 0 ω, suppB K t = suppB K' t) : K = K' := by
  have h : ∀ φ ∈ capN θ ω, supportFn K φ = supportFn K' φ := by
    intro φ hφ
    simp only [capN, capJ, mem_union, mem_image, mem_insert_iff, mem_singleton_iff] at hφ
    rcases hφ with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | rfl | rfl
    · exact ha t ht
    · exact hb t ht
    · rw [hK.supp_end_pi, hK'.supp_end_pi]
    · rw [hK.supp_floor, hK'.supp_floor]
  ext p
  rw [hK.mem_iff, hK'.mem_iff]
  exact forall₂_congr fun φ hφ => by rw [h φ hφ]

/-- The squares of Theorem 8.4.5(a) for a partial turn are integrable. -/
theorem t845_intervalIntegrable_squaresP (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2)
    {a b : ℝ → ℝ} {La Lb : NNReal} (ha : LipschitzWith La a) (hb : LipschitzWith Lb b) :
    IntervalIntegrable (fun t => FnP.fLP θ ω a b t ^ 2 + FnP.mLP θ ω b t ^ 2) volume 0 ω := by
  have hbc := hb.continuous
  have hBs : Continuous (FnP.BsP θ ω) := FnP.continuous_BsP
  have hyc : Continuous (FnP.yDP θ ω b) := by unfold FnP.yDP; fun_prop
  have hcot := FnP.continuousOn_cotE hω0 hωθ hθ1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hyc.continuousOn.mul hcot)
  have hwm : Measurable fun t => FnP.yDP θ ω b t * FnP.cotE θ ω t := by
    unfold FnP.cotE
    exact hyc.measurable.mul ((continuous_cos.comp (continuous_add_const _)).measurable.div
      (continuous_sin.comp (continuous_add_const _)).measurable)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = La + Lb + K := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hω0.le⟩)
  have hda : ∀ t ∈ Icc 0 ω, |deriv a t| ≤ M := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) ha
    rw [Real.norm_eq_abs] at this
    have := Lb.2; linarith
  have hdb : ∀ t ∈ Icc 0 ω, |deriv b t| ≤ M := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hb
    rw [Real.norm_eq_abs] at this
    have := La.2; linarith
  have hwM : ∀ t ∈ Icc 0 ω, |FnP.yDP θ ω b t * FnP.cotE θ ω t| ≤ M := fun t ht => by
    have := hK t ht
    rw [Real.norm_eq_abs, Pi.mul_apply] at this
    have := La.2; have := Lb.2; linarith
  have hac := ha.continuous
  have hAs : Continuous (FnP.AsP θ ω) := FnP.continuous_AsP
  have hAsd : Continuous (FnP.AsdP θ ω) := FnP.continuous_AsdP
  have hBsd : Continuous (FnP.BsdP θ ω) := FnP.continuous_BsdP
  have hxc : Continuous (FnP.xDP θ ω a) := by unfold FnP.xDP; fun_prop
  exact Fn.intervalIntegrable_of_bdd hω0.le
    (fun p : ℝ × ℝ × ℝ × ℝ =>
      ((FnP.yDP θ ω b p.1 - cos θ * FnP.xDP θ ω a p.1) / sin θ - (p.2.1 - FnP.AsdP θ ω p.1)) ^ 2 +
        (p.2.2.2 - (p.2.2.1 - FnP.BsdP θ ω p.1)) ^ 2)
    (by fun_prop) (measurable_deriv a) (measurable_deriv b) hwm M hda hdb hwM

/-- **Proposition 8.4.3** for the cap `K_{θ,ω}`, `ω < θ`: `Q(K_{θ,ω}) = Q*_I(θ, ω)`. -/
theorem t845_qone_cap_partial (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) :
    Qone θ ω (cap841K θ ω) = FnP.QstarI θ ω := by
  have hK := cap841_isCapθ hθ1 hω0 hωθ.le
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty
  have ha1 : suppA θ (cap841K θ ω) ω = 1 := hK.supp_end
  have hb1 : suppB (cap841K θ ω) 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  have ha : ∀ t ∈ Icc 0 ω, suppA θ (cap841K θ ω) t = 1 + FnP.AsP θ ω t := fun t ht =>
    (cap841_supportData_partial hθ1 hω0 hωθ ht).1
  have hb : ∀ t ∈ Icc 0 ω, suppB (cap841K θ ω) t = 1 + FnP.BsP θ ω t := fun t ht =>
    (cap841_supportData_partial hθ1 hω0 hωθ ht).2
  rw [Qone_eq_PhiP hω0 hωθ hθ1 hK, FnP.PhiP_eq hω0 hωθ hθ1 hLa hLb ha1 hb1]
  have hz : ∫ t in (0 : ℝ)..ω, (FnP.fLP θ ω (suppA θ (cap841K θ ω)) (suppB (cap841K θ ω)) t ^ 2 +
      FnP.mLP θ ω (suppB (cap841K θ ω)) t ^ 2) = 0 := by
    rw [intervalIntegral.integral_of_le hω0.le]
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ ω := by rw [ae_iff]; simp
    have : (fun t => FnP.fLP θ ω (suppA θ (cap841K θ ω)) (suppB (cap841K θ ω)) t ^ 2 +
        FnP.mLP θ ω (suppB (cap841K θ ω)) t ^ 2)
        =ᵐ[volume.restrict (Ioc 0 ω)] fun _ => (0 : ℝ) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne] with t htω ht
      have ht' : t ∈ Ioo 0 ω := ⟨ht.1, lt_of_le_of_ne ht.2 htω⟩
      have hnhds : Ioo 0 ω ∈ 𝓝 t := Ioo_mem_nhds ht'.1 ht'.2
      have hda : deriv (suppA θ (cap841K θ ω)) t = FnP.AsdP θ ω t :=
        (((FnP.hasDerivAt_AsP t).const_add 1).congr_of_eventuallyEq (by
          filter_upwards [hnhds] with z hz using ha z (Ioo_subset_Icc_self hz))).deriv
      have hdb : deriv (suppB (cap841K θ ω)) t = FnP.BsdP θ ω t :=
        (((FnP.hasDerivAt_BsP t).const_add 1).congr_of_eventuallyEq (by
          filter_upwards [hnhds] with z hz using hb z (Ioo_subset_Icc_self hz))).deriv
      simp only [FnP.fLP, FnP.mLP, FnP.xDP, FnP.yDP, hda, hdb, ha t (Ioo_subset_Icc_self ht'),
        hb t (Ioo_subset_Icc_self ht')]
      ring
    rw [integral_congr_ae this]; simp
  rw [hz]; ring

/-- **Theorem 8.4.5(b), partial turn `ω < θ`**, as printed: for `0 < ω < θ < π/2`, every
`ω`-cap has `Q(K) ≤ Q(K_{θ,ω})`, and only `K_{θ,ω}` attains this upper bound. -/
theorem thm845b_partial (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ ω K) :
    Qone θ ω K ≤ Qone θ ω (cap841K θ ω) ∧
      (Qone θ ω K = Qone θ ω (cap841K θ ω) ↔ K = cap841K θ ω) := by
  rw [t845_qone_cap_partial hω0 hωθ hθ1]
  refine ⟨qone_le_QstarI hω0 hωθ hθ1 hK, ⟨fun hQ => ?_, fun h => ?_⟩⟩
  swap
  · rw [h, t845_qone_cap_partial hω0 hωθ hθ1]
  obtain ⟨hs, hc, hε⟩ := FnP.trig_ne hω0 hωθ hθ1
  have hKθ := cap841_isCapθ hθ1 hω0 hωθ.le
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty
  have ha1 : suppA θ K ω = 1 := hK.supp_end
  have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  set a := suppA θ K
  set b := suppB K
  rw [Qone_eq_PhiP hω0 hωθ hθ1 hK, FnP.PhiP_eq hω0 hωθ hθ1 hLa hLb ha1 hb1] at hQ
  -- the squares vanish almost everywhere
  have hI : ∫ t in (0 : ℝ)..ω, (FnP.fLP θ ω a b t ^ 2 + FnP.mLP θ ω b t ^ 2) = 0 := by
    linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hω0.le
    (ae_of_all _ fun t => by positivity)
    (t845_intervalIntegrable_squaresP hω0 hωθ hθ1 hLa hLb),
    EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hI
  have hsq : ∀ᵐ t, t ∈ Ioo 0 ω → FnP.fLP θ ω a b t = 0 ∧ FnP.mLP θ ω b t = 0 := by
    filter_upwards [hI] with t ht ht'
    have h2 : FnP.fLP θ ω a b t ^ 2 + FnP.mLP θ ω b t ^ 2 = 0 := ht (Ioo_subset_Ioc_self ht')
    have h3 := sq_nonneg (FnP.fLP θ ω a b t)
    have h4 := sq_nonneg (FnP.mLP θ ω b t)
    exact ⟨pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith),
      pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)⟩
  have hsinE : ∀ t ∈ Icc 0 ω, 0 < sin (t + (θ - ω)) := fun t ht =>
    FnP.sin_add_eps_pos hω0 hωθ hθ1 ht
  -- `y = 0` on `[0, ω]`: `y / sin(t + ε)` is constant and `y(0) = 0`
  have hy : ∀ t ∈ Icc 0 ω, FnP.yDP θ ω b t = 0 := by
    intro t ht
    have hne : ∀ z ∈ Icc 0 t, sin (z + (θ - ω)) ≠ 0 := fun z hz =>
      (hsinE z ⟨hz.1, hz.2.trans ht.2⟩).ne'
    have hac : AbsolutelyContinuousOnInterval (fun z => (sin (z + (θ - ω)))⁻¹) 0 t := by
      refine ContDiffOn.absolutelyContinuousOnInterval ?_
      refine (contDiff_sin.comp (contDiff_id.add contDiff_const)).contDiffOn.inv fun z hz => ?_
      rw [uIcc_of_le ht.1] at hz
      exact hne z hz
    have := Fn.eq_mul_of_ac (g' := fun z => deriv b z - FnP.BsdP θ ω z)
      (h' := fun z => -cos (z + (θ - ω)) / sin (z + (θ - ω)) ^ 2) ht.1
      (Fn.ac_of_lipschitz hLb FnP.contDiff_BsP 0 t) hac
      (by
        filter_upwards [hLb.ae_differentiableAt] with z hz _
        exact (hz.hasDerivAt.sub_const 1).sub (FnP.hasDerivAt_BsP z))
      (fun z hz => by
        have := ((hasDerivAt_id z).add_const (θ - ω)).sin.inv (hne z (Ioo_subset_Icc_self hz))
        refine this.congr_deriv ?_
        simp only [id]; ring)
      (by
        filter_upwards [hsq] with z hz hz'
        have h := (hz ⟨hz'.1, hz'.2.trans_le ht.2⟩).2
        have hsz := hne z (Ioo_subset_Icc_self hz')
        simp only [FnP.mLP, FnP.cotE, FnP.yDP] at h
        linear_combination (-(sin (z + (θ - ω)))⁻¹) * h)
    have h0 : b 0 - 1 - FnP.BsP θ ω 0 = 0 := by
      simp [hb1, FnP.BsP_zero hc]
    rw [h0, zero_mul] at this
    have := (mul_eq_zero.1 this.symm).resolve_right (inv_ne_zero (hne t ⟨ht.1, le_rfl⟩))
    simpa [FnP.yDP] using this
  -- `x = 0` on `[0, ω]`: `x' + k x = 0` and `x(ω) = 0`
  have hx : ∀ t ∈ Icc 0 ω, FnP.xDP θ ω a t = 0 := by
    intro t ht
    set k := cos θ / sin θ with hk
    have := Fn.eq_mul_of_ac (g' := fun z => deriv a z - FnP.AsdP θ ω z)
      (h' := fun z => k * exp (k * z)) ht.2
      (Fn.ac_of_lipschitz hLa FnP.contDiff_AsP t ω) (Fn.ac_exp k t ω)
      (by
        filter_upwards [hLa.ae_differentiableAt] with z hz _
        exact (hz.hasDerivAt.sub_const 1).sub (FnP.hasDerivAt_AsP z))
      (fun z _ => ((hasDerivAt_id z).const_mul k).exp.congr_deriv (by simp only [id]; ring))
      (by
        filter_upwards [hsq] with z hz hz'
        have h := (hz ⟨ht.1.trans_lt hz'.1, hz'.2⟩).1
        have hyz := hy z ⟨ht.1.trans hz'.1.le, hz'.2.le⟩
        simp only [FnP.fLP, hyz] at h
        simp only [FnP.xDP] at h
        rw [hk]
        linear_combination (-(exp (cos θ / sin θ * z))) * h)
    have h0 : a ω - 1 - FnP.AsP θ ω ω = 0 := by
      simp [ha1, FnP.AsP_self hc hε]
    rw [h0, zero_mul] at this
    have := (mul_eq_zero.1 this).resolve_right (exp_pos _).ne'
    simpa [FnP.xDP] using this
  refine t845_eq_of_supports hK hKθ (fun t ht => ?_) (fun t ht => ?_)
  · have e := hx t ht
    simp only [FnP.xDP] at e
    rw [show suppA θ (cap841K θ ω) t = _ from (cap841_supportData_partial hθ1 hω0 hωθ ht).1]
    change a t = _; linarith
  · have e := hy t ht
    simp only [FnP.yDP] at e
    rw [show suppB (cap841K θ ω) t = _ from (cap841_supportData_partial hθ1 hω0 hωθ ht).2]
    change b t = _; linarith

/-- **Theorem 8.4.5(a), partial turn**, in the printed form: for `0 < ω < θ < π/2` and every
`ω`-cap `K`, `Q(K) = Q(K_{θ,ω}) − ½ ∫_0^ω (f_L² + m_L²) dt`, where `L` is the difference of the
support data of `K` and of `K_{θ,ω}` (`Acute.FnP.fLP`, `Acute.FnP.mLP`). -/
theorem thm845a_partial (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ ω K) :
    Qone θ ω K = Qone θ ω (cap841K θ ω) - (1 / 2) * ∫ t in (0 : ℝ)..ω,
      (FnP.fLP θ ω (suppA θ K) (suppB K) t ^ 2 + FnP.mLP θ ω (suppB K) t ^ 2) := by
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty
  have ha1 : suppA θ K ω = 1 := hK.supp_end
  have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  rw [t845_qone_cap_partial hω0 hωθ hθ1, Qone_eq_PhiP hω0 hωθ hθ1 hK,
    FnP.PhiP_eq hω0 hωθ hθ1 hLa hLb ha1 hb1]

end AngledSofa.Paper
