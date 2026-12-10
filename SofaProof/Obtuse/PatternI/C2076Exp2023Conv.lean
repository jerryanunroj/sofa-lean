import SofaProof.Obtuse.PatternI.C2076Exp2023Poly

/-!
# Lemma 7.1.3 at moving mesh points

"If `K_i → K` and `t_i → t`, then `f^±_{K_i}(t_i) → f_K(t)` whenever the limiting `α(t)`-face is a
point. The analogous statement holds for `g` at a singleton `β(t)`-face." (Lemma 7.1.3; the
Lean version in `ArmConv.lean` has `t_i = t`.)

* `tendsto_of_mem_edge_moving`: points of the faces `e_{K_i}(ψ_i)`, `ψ_i → ψ`, converge to the
  point `e_K(ψ)`. The proof follows `Sofa.exists_hausdorffDist_edge_subset_ball`, adding the
  Lipschitz bounds in the angle.
* `tendsto_innerC_moving`: the inner corners converge.
* `tendsto_sFr`, `tendsto_sFl`, `tendsto_sGr`, `tendsto_sGl`, `tendsto_cornerH`: the arms and the
  corner height.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

section Limit

variable {ι : Type*} {l : Filter ι} {Ks : ι → Set ℝ²}
  (hKs : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty) (hK : IsCompact K)
  (hne : K.Nonempty) (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) l (𝓝 0))
include hKs hKsne hK hne hlim

/-- The sets are eventually in a common ball. -/
theorem eventually_norm_le : ∃ R, (∀ p ∈ K, ‖p‖ ≤ R) ∧ ∀ᶠ i in l, ∀ p ∈ Ks i, ‖p‖ ≤ R := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  refine ⟨R0 + 1, fun p hp => (hR0 p hp).trans (by linarith), ?_⟩
  filter_upwards [(tendsto_order.1 hlim).2 1 one_pos] with i hi p hp
  have hfin : Metric.hausdorffEDist (Ks i) K ≠ ⊤ :=
    hausdorffEDist_ne_top_of_isCompact (hKs i) hK (hKsne i) hne
  obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hp hi hfin
  have := hR0 q hq
  rw [dist_eq_norm] at hpq
  have h3 := norm_le_insert' p q
  linarith [norm_sub_rev p q]

/-- `h_{K_i}(ψ_i) → h_K(ψ)`. -/
theorem tendsto_supportFn_moving {ψs : ι → ℝ} {ψ : ℝ} (hψ : Tendsto ψs l (𝓝 ψ)) :
    Tendsto (fun i => supportFn (Ks i) (ψs i)) l (𝓝 (supportFn K ψ)) := by
  have hc := (continuous_supportFn hK hne).tendsto ψ |>.comp hψ
  rw [Metric.tendsto_nhds] at hc hlim ⊢
  intro ε hε
  filter_upwards [hc (ε / 2) (by linarith), hlim (ε / 2) (by linarith)] with i h1 h2
  have h3 := abs_supportFn_sub_le_hausdorffDist (hKs i) hK (hKsne i) hne (ψs i)
  simp only [Function.comp, Real.dist_eq, sub_zero] at h1 h2 ⊢
  rw [abs_of_nonneg hausdorffDist_nonneg] at h2
  calc |supportFn (Ks i) (ψs i) - supportFn K ψ|
      ≤ |supportFn (Ks i) (ψs i) - supportFn K (ψs i)| + |supportFn K (ψs i) - supportFn K ψ| :=
        abs_sub_le _ _ _
    _ < ε := by linarith

/-- Points of the faces `e_{K_i}(ψ_i)` converge to the point face `e_K(ψ)`. -/
theorem tendsto_of_mem_edge_moving {ψs : ι → ℝ} {ψ : ℝ} (hψ : Tendsto ψs l (𝓝 ψ))
    (hdeg : edgeLength K ψ = 0) {ps : ι → ℝ²} (hps : ∀ᶠ i in l, ps i ∈ edge (Ks i) (ψs i)) :
    Tendsto ps l (𝓝 (vtxP K ψ)) := by
  obtain ⟨R, hRK, hRKs⟩ := eventually_norm_le hKs hKsne hK hne hlim
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hRK _ hne.some_mem)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set q := vtxP K ψ
  set S := K \ ball q (ε / 2)
  have hScpt : IsCompact S := hK.of_isClosed_subset (hK.isClosed.sdiff isOpen_ball) sdiff_subset
  have hgap : ∃ c > 0, ∀ p ∈ S, ⟪p, u ψ⟫ ≤ supportFn K ψ - c := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨1, one_pos, fun p hp => absurd hp (by rw [hSe]; exact notMem_empty p)⟩
    · obtain ⟨p₀, hp₀S, hp₀⟩ := exists_supportFn_eq hScpt hSne ψ
      have hlt : supportFn S ψ < supportFn K ψ := by
        rcases lt_or_eq_of_le (hp₀ ▸ le_supportFn hK hp₀S.1 ψ) with h | h
        · exact h
        · exfalso
          have hedge : p₀ ∈ edge K ψ := ⟨hp₀S.1, show ⟪p₀, u ψ⟫ = supportFn K ψ by rw [hp₀]; exact h⟩
          rw [Sofa.edge_eq_singleton hK hne hdeg, mem_singleton_iff] at hedge
          exact hp₀S.2 (by rw [hedge]; exact mem_ball_self (by linarith))
      exact ⟨supportFn K ψ - supportFn S ψ, by linarith,
        fun p hp => by have := le_supportFn hScpt hp ψ; linarith⟩
  obtain ⟨c, hc0, hcS⟩ := hgap
  have hψ' := (tendsto_supportFn_moving hKs hKsne hK hne hlim hψ)
  rw [Metric.tendsto_nhds] at hψ hψ' hlim
  filter_upwards [hps, hRKs, hψ (c / (6 * (R + 1))) (by positivity), hψ' (c / 3) (by linarith),
    hlim (min (ε / 2) (c / 6)) (lt_min (by linarith) (by linarith))] with i hpi hRi hψi hhi hdi
  simp only [Real.dist_eq, sub_zero] at hψi hhi hdi
  rw [abs_of_nonneg hausdorffDist_nonneg] at hdi
  have hdε : hausdorffDist (Ks i) K < ε / 2 := lt_of_lt_of_le hdi (min_le_left _ _)
  have hdc : hausdorffDist (Ks i) K < c / 6 := lt_of_lt_of_le hdi (min_le_right _ _)
  set p := ps i
  have hpK' : ⟪p, u (ψs i)⟫ = supportFn (Ks i) (ψs i) := hpi.2
  have hp1 : ⟪p, u ψ⟫ ≥ ⟪p, u (ψs i)⟫ - R * |ψs i - ψ| := by
    have h1 : ⟪p, u ψ⟫ = ⟪p, u (ψs i)⟫ + ⟪p, u ψ - u (ψs i)⟫ := by rw [inner_sub_right]; ring
    have h2 : |⟪p, u ψ - u (ψs i)⟫| ≤ ‖p‖ * ‖u ψ - u (ψs i)‖ := abs_real_inner_le_norm _ _
    have h3 : ‖p‖ * ‖u ψ - u (ψs i)‖ ≤ R * |ψs i - ψ| := by
      rw [abs_sub_comm]
      exact mul_le_mul (hRi p hpi.1) (norm_u_sub_u_le _ _) (norm_nonneg _) hR0
    linarith [(abs_le.1 h2).1]
  have hRψ : R * |ψs i - ψ| ≤ c / 6 := by
    have : |ψs i - ψ| ≤ c / (6 * (R + 1)) := hψi.le
    calc R * |ψs i - ψ| ≤ (R + 1) * (c / (6 * (R + 1))) :=
          mul_le_mul (by linarith) this (abs_nonneg _) (by linarith)
      _ = c / 6 := by field_simp
  have hpu : supportFn K ψ - c / 3 - c / 6 ≤ ⟪p, u ψ⟫ := by
    rw [hpK'] at hp1; linarith [(abs_lt.1 hhi).1]
  obtain ⟨q', hq'K, hpq'⟩ := hK.exists_infDist_eq_dist hne p
  have hdist : dist p q' ≤ hausdorffDist (Ks i) K := by
    rw [← hpq']
    exact infDist_le_hausdorffDist_of_mem (edge_subset _ _ hpi)
      (hausdorffEDist_ne_top_of_isCompact (hKs i) hK (hKsne i) hne)
  have hq'u : ⟪p, u ψ⟫ - dist p q' ≤ ⟪q', u ψ⟫ := by
    have h1 : ⟪p, u ψ⟫ - ⟪q', u ψ⟫ = ⟪p - q', u ψ⟫ := by rw [inner_sub_left]
    have h2 : ⟪p - q', u ψ⟫ ≤ ‖p - q'‖ := by
      calc ⟪p - q', u ψ⟫ ≤ ‖p - q'‖ * ‖u ψ‖ := real_inner_le_norm _ _
        _ = ‖p - q'‖ := by rw [norm_u, mul_one]
    rw [dist_eq_norm]; linarith
  have hq'ball : q' ∈ ball q (ε / 2) := by
    by_contra hcon
    have := hcS q' ⟨hq'K, hcon⟩
    linarith
  calc dist p q ≤ dist p q' + dist q' q := dist_triangle _ _ _
    _ < ε := by have := mem_ball.1 hq'ball; linarith

theorem tendsto_vtxP_moving {ψs : ι → ℝ} {ψ : ℝ} (hψ : Tendsto ψs l (𝓝 ψ))
    (hdeg : edgeLength K ψ = 0) : Tendsto (fun i => vtxP (Ks i) (ψs i)) l (𝓝 (vtxP K ψ)) :=
  tendsto_of_mem_edge_moving hKs hKsne hK hne hlim hψ hdeg
    (Eventually.of_forall fun i => vtxP_mem_edge (hKs i) (hKsne i) _)

theorem tendsto_vtxM_moving {ψs : ι → ℝ} {ψ : ℝ} (hψ : Tendsto ψs l (𝓝 ψ))
    (hdeg : edgeLength K ψ = 0) : Tendsto (fun i => vtxM (Ks i) (ψs i)) l (𝓝 (vtxP K ψ)) :=
  tendsto_of_mem_edge_moving hKs hKsne hK hne hlim hψ hdeg
    (Eventually.of_forall fun i => vtxM_mem_edge (hKs i) (hKsne i) _)

theorem tendsto_edgeMax_moving {ψs : ι → ℝ} {ψ : ℝ} (hψ : Tendsto ψs l (𝓝 ψ))
    (hdeg : edgeLength K ψ = 0) :
    Tendsto (fun i => edgeMax (Ks i) (ψs i)) l (𝓝 (edgeMax K ψ)) := by
  have h : Tendsto (fun i => ⟪vtxP (Ks i) (ψs i), v (ψs i)⟫) l (𝓝 ⟪vtxP K ψ, v ψ⟫) :=
    (tendsto_vtxP_moving hKs hKsne hK hne hlim hψ hdeg).inner
      ((continuous_v.tendsto ψ).comp hψ)
  simp only [Function.comp_def, inner_vtxP_v] at h
  exact h

theorem tendsto_edgeMin_moving {ψs : ι → ℝ} {ψ : ℝ} (hψ : Tendsto ψs l (𝓝 ψ))
    (hdeg : edgeLength K ψ = 0) :
    Tendsto (fun i => edgeMin (Ks i) (ψs i)) l (𝓝 (edgeMax K ψ)) := by
  have h : Tendsto (fun i => ⟪vtxM (Ks i) (ψs i), v (ψs i)⟫) l (𝓝 ⟪vtxP K ψ, v ψ⟫) :=
    (tendsto_vtxM_moving hKs hKsne hK hne hlim hψ hdeg).inner
      ((continuous_v.tendsto ψ).comp hψ)
  simp only [Function.comp_def, inner_vtxM_v, inner_vtxP_v] at h
  exact h

theorem tendsto_innerC_moving {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts l (𝓝 t)) :
    Tendsto (fun i => innerC θ (Ks i) (ts i)) l (𝓝 (innerC θ K t)) := by
  have hal : Tendsto (fun i => al θ (ts i)) l (𝓝 (al θ t)) := by
    unfold al; exact ht.add_const _
  have hbe : Tendsto (fun i => be (ts i)) l (𝓝 (be t)) := by
    unfold be; exact ht.add_const _
  have ha := tendsto_supportFn_moving hKs hKsne hK hne hlim hal
  have hb := tendsto_supportFn_moving hKs hKsne hK hne hlim hbe
  have hva : Tendsto (fun i => v (al θ (ts i))) l (𝓝 (v (al θ t))) :=
    (continuous_v.tendsto _).comp hal
  have hvb : Tendsto (fun i => v (be (ts i))) l (𝓝 (v (be t))) :=
    (continuous_v.tendsto _).comp hbe
  have hua : Tendsto (fun i => u (al θ (ts i))) l (𝓝 (u (al θ t))) :=
    (continuous_u.tendsto _).comp hal
  have hub : Tendsto (fun i => u (be (ts i))) l (𝓝 (u (be t))) :=
    (continuous_u.tendsto _).comp hbe
  unfold innerC outerC wθ
  exact (((hb.smul hva).sub (ha.smul hvb)).const_smul _).sub ((hua.add hub).const_smul _)

theorem tendsto_cornerH {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts l (𝓝 t)) :
    Tendsto (fun i => cornerH θ (Ks i) (ts i)) l (𝓝 (cornerH θ K t)) := by
  unfold cornerH
  exact ((PiLp.continuous_apply 2 _ 1).tendsto _).comp
    (tendsto_innerC_moving hKs hKsne hK hne hlim ht)

theorem tendsto_inner_innerC_v {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts l (𝓝 t)) (f : ℝ → ℝ)
    (hf : Continuous f) :
    Tendsto (fun i => ⟪innerC θ (Ks i) (ts i), v (f (ts i))⟫) l
      (𝓝 ⟪innerC θ K t, v (f t)⟫) :=
  (tendsto_innerC_moving hKs hKsne hK hne hlim ht).inner
    ((continuous_v.tendsto _).comp ((hf.tendsto t).comp ht))

variable {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts l (𝓝 t))
include ht

omit hKs hKsne hK hne hlim in
theorem tendsto_al' : Tendsto (fun i => al θ (ts i)) l (𝓝 (al θ t)) := by
  unfold al; exact ht.add_const _

omit hKs hKsne hK hne hlim in
theorem tendsto_be' : Tendsto (fun i => be (ts i)) l (𝓝 (be t)) := by
  unfold be; exact ht.add_const _

theorem tendsto_sFr (hdeg : edgeLength K (al θ t) = 0) :
    Tendsto (fun i => sFr θ (Ks i) (ts i)) l (𝓝 (sFl θ K t)) := by
  have e : sFl θ K t = ⟪innerC θ K t, v (al θ t)⟫ - edgeMax K (al θ t) := by
    have := sFr_sub_sFl θ K t; rw [hdeg] at this; simp only [sFr] at this; linarith
  rw [e]
  exact (tendsto_inner_innerC_v hKs hKsne hK hne hlim ht (al θ) (by unfold al; fun_prop)).sub
    (tendsto_edgeMax_moving hKs hKsne hK hne hlim (tendsto_al' ht) hdeg)

theorem tendsto_sFl (hdeg : edgeLength K (al θ t) = 0) :
    Tendsto (fun i => sFl θ (Ks i) (ts i)) l (𝓝 (sFl θ K t)) := by
  have e : sFl θ K t = ⟪innerC θ K t, v (al θ t)⟫ - edgeMax K (al θ t) := by
    have := sFr_sub_sFl θ K t; rw [hdeg] at this; simp only [sFr] at this; linarith
  rw [e]
  exact (tendsto_inner_innerC_v hKs hKsne hK hne hlim ht (al θ) (by unfold al; fun_prop)).sub
    (tendsto_edgeMin_moving hKs hKsne hK hne hlim (tendsto_al' ht) hdeg)

theorem tendsto_sGr (hdeg : edgeLength K (be t) = 0) :
    Tendsto (fun i => sGr θ (Ks i) (ts i)) l (𝓝 (sGr θ K t)) :=
  (tendsto_edgeMax_moving hKs hKsne hK hne hlim (tendsto_be' ht) hdeg).sub
    (tendsto_inner_innerC_v hKs hKsne hK hne hlim ht be (by unfold be; fun_prop))

theorem tendsto_sGl (hdeg : edgeLength K (be t) = 0) :
    Tendsto (fun i => sGl θ (Ks i) (ts i)) l (𝓝 (sGr θ K t)) :=
  (tendsto_edgeMin_moving hKs hKsne hK hne hlim (tendsto_be' ht) hdeg).sub
    (tendsto_inner_innerC_v hKs hKsne hK hne hlim ht be (by unfold be; fun_prop))

end Limit

end AngledSofa.Obtuse.PatternI.C2076.E2023
