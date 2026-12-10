import SofaProof.Obtuse.PatternI.C2076Props
import SofaProof.ThreePhase.ThetaC
import SofaProof.ThreePhase.G3Mono

/-!
# Theorem 20.6.3 (no marginal contact and a balance identity): the reduction

The printed proof: "For `d` near `1` let `K(d) = {z₂ ≥ 0} ∩ ⋂_{ψ ∈ J} {z · u_ψ ≤ h_K(ψ) + d − 1}`
(all outer walls moved out by `d − 1`, the floor kept), and `V(d) = |K(d) ∖ N|` with the niche
of `K` *kept fixed*." It then proves three things.

* **Comparison with dilation** (`dil2063`, proved here): "At every time the two displaced outer
  walls and the original inner walls form a hallway of width `d`. Every point of `K(d) ∖ N` lies
  in all these hallways and has height between zero and `d`. Scaling by `1/d` therefore gives a
  member of `S_I`. Hence `V(d) ≤ d²M`, `V(1) = M`."
* The one-sided derivatives `V'_-(1) = L_e` and `V'_+(1) = L_e + L_z`, from the speed of the
  boundary and the analysis of which side survives. We use the two inequalities that the
  conclusion needs, as the open Props `Outer2063` (`V'_+(1) ≥ L_e + L_z`) and `Inner2063`
  (`V'_-(1) ≤ L_e`).
* The conclusion (`thm2063_of`): "Since `g(d) = d²M − V(d) ≥ 0` and `g(1) = 0`,
  `g'_+(1) ≥ 0 ≥ g'_-(1)`, i.e. `L_e + L_z ≤ 2M ≤ L_e`. So `L_z = 0` and `L_e = 2M`."

## Main definitions

* `Kd θ K d = K(d)`, `Vd θ K d = V(d)`.
* `Outer2063`, `Inner2063`: the two one-sided derivative bounds (open).

## Main statements

* `T2063.Kd_one`: `K(1) = K`.
* `dil2063`: `V(d) ≤ d² µ*_I` for `d > 0`.
* `thm2063_of`: **Theorem 20.6.3** from `Outer2063` and `Inner2063`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

/-- `K(d) = {z₂ ≥ 0} ∩ ⋂_{ψ ∈ J} {z · u_ψ ≤ h_K(ψ) + d − 1}`: all outer walls moved out by
`d − 1`, the floor kept (proof of Theorem 20.6.3). -/
def Kd (θ : ℝ) (K : Set ℝ²) (d : ℝ) : Set ℝ² :=
  {z | 0 ≤ z 1} ∩ ⋂ ψ ∈ Jθ θ, hpLe ψ (supportFn K ψ + (d - 1))

/-- `V(d) = |K(d) ∖ N|`, with the niche `N = N(K)` of `K` kept fixed. -/
def Vd (θ : ℝ) (K : Set ℝ²) (d : ℝ) : ℝ≥0∞ := volume (Kd θ K d \ nicheI θ K)

/-- **The outward variation** (proof of Theorem 20.6.3, `V'_+(1) ≥ L_e + L_z`). The printed
argument: "Consequently the polar area element of the added or removed layer, divided by
`|d − 1|`, tends to `w(n) dH¹(p)`. The uniform bounds permit dominated convergence after
restricting this layer to the complement of the fixed niche, once we determine which side of
`p` survives on almost every ray. [...] Away from `cl N` both sides survive, and in `N` neither
does. [...] Taking `v = e` and `v = −e` shows that only the outer side survives at marginal
points. The floor has speed zero, so `V'_-(1) = L_e`, `V'_+(1) = L_e + L_z`."

Here is the inequality `V'_+(1) ≥ L_e + L_z` of this identity: for every `c < L_e + L_z`,
`V(d) − V(1) ≥ c (d − 1)` for all `d > 1` close to `1`. -/
def Outer2063 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    areaI θ K = muI θ → 1 / sin θ < floorLen K →
    ∀ c : ℝ≥0∞, c < Measure.hausdorffMeasure 1 (Eset θ K) + Measure.hausdorffMeasure 1 (Zset θ K) →
      ∀ᶠ d in 𝓝[>] (1 : ℝ), c * ENNReal.ofReal (d - 1) ≤ Vd θ K d - Vd θ K 1

/-- **The inward variation** (proof of Theorem 20.6.3, `V'_-(1) ≤ L_e`). The printed
argument: "An inward displacement at the same contact may cut away only points already lost to
the niche. [...] Away from `cl N` both sides survive, and in `N` neither does. [...] Taking
`v = e` and `v = −e` shows that only the outer side survives at marginal points. The floor has
speed zero, so `V'_-(1) = L_e`, `V'_+(1) = L_e + L_z`."

Here is the inequality `V'_-(1) ≤ L_e` of this identity: for every `c > L_e`,
`V(1) − V(d) ≤ c (1 − d)` for all `d < 1` close to `1`. -/
def Inner2063 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    areaI θ K = muI θ → 1 / sin θ < floorLen K →
    ∀ c : ℝ≥0∞, Measure.hausdorffMeasure 1 (Eset θ K) < c →
      ∀ᶠ d in 𝓝[<] (1 : ℝ), Vd θ K 1 - Vd θ K d ≤ c * ENNReal.ofReal (1 - d)

namespace T2063

variable {θ : ℝ} {K : Set ℝ²}

theorem top_mem (hθ : 0 ≤ θ) : π / 2 ∈ Jθ θ := ⟨by linarith, by linarith⟩

/-- `K(1) = K`. -/
theorem Kd_one (hK : IsCapI θ K) (hθ : 0 ≤ θ) : Kd θ K 1 = K := by
  have e : Kd θ K 1 = Hstrip ∩ ⋂ ψ ∈ Jθ θ, hpLe ψ (supportFn K ψ) := by
    ext z
    simp only [Kd, sub_self, add_zero, mem_inter_iff, mem_iInter₂, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      have := h2 _ (top_mem hθ)
      change ⟪z, u (π / 2)⟫ ≤ _ at this
      rw [inner_u_pi_div_two, hK.supp_top] at this
      exact this
    · rintro ⟨h1, h2⟩
      exact ⟨h1.1, h2⟩
  rw [e, ← hK.eq_iInter]

theorem isClosed_Kd (θ : ℝ) (K : Set ℝ²) (d : ℝ) : IsClosed (Kd θ K d) :=
  (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_biInter fun ψ _ => isClosed_hpLe ψ _)

/-- Points of `K(d)` have height at most `d` and bounded abscissa. -/
theorem bounds (hK : IsCapI θ K) (h0 : π / 2 < θ) (hπ : θ < π) {d : ℝ} {z : ℝ²}
    (hz : z ∈ Kd θ K d) :
    0 ≤ z 1 ∧ z 1 ≤ d ∧
      |z 0| * sin θ ≤ max (supportFn K (π / 2 - θ)) (supportFn K (π / 2 + θ)) + |d - 1| +
        |d| * |cos θ| := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  obtain ⟨h1, h2⟩ := hz
  simp only [mem_iInter₂] at h2
  have ht := h2 _ (top_mem hθ)
  change ⟪z, u (π / 2)⟫ ≤ _ at ht
  rw [inner_u_pi_div_two, hK.supp_top] at ht
  have hl := h2 _ (⟨le_rfl, by linarith⟩ : π / 2 - θ ∈ Jθ θ)
  have hr := h2 _ (⟨by linarith, le_rfl⟩ : π / 2 + θ ∈ Jθ θ)
  change ⟪z, u _⟫ ≤ _ at hl hr
  rw [inner_u_decomp, cos_pi_div_two_sub, sin_pi_div_two_sub] at hl
  rw [inner_u_decomp, cos_add, sin_add, cos_pi_div_two, sin_pi_div_two] at hr
  refine ⟨h1, by linarith, ?_⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hz1 : |z 1| ≤ |d| := by
    rw [abs_of_nonneg h1]; exact (by linarith : z 1 ≤ d).trans (le_abs_self d)
  have hc : |z 1 * cos θ| ≤ |d| * |cos θ| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz1 (abs_nonneg _)
  have a1 := abs_le.1 hc
  have b1 := le_abs_self (d - 1)
  have m1 := le_max_left (supportFn K (π / 2 - θ)) (supportFn K (π / 2 + θ))
  have m2 := le_max_right (supportFn K (π / 2 - θ)) (supportFn K (π / 2 + θ))
  rcases abs_cases (z 0) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith

theorem isCompact_Kd (hK : IsCapI θ K) (h0 : π / 2 < θ) (hπ : θ < π) (d : ℝ) :
    IsCompact (Kd θ K d) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  set C := max (supportFn K (π / 2 - θ)) (supportFn K (π / 2 + θ)) + |d - 1| + |d| * |cos θ|
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_Kd θ K d) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨C / sin θ + |d|, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := bounds hK h0 hπ hz
  have hx : |z 0| ≤ C / sin θ := by rw [le_div_iff₀ hs]; exact h3
  have hy : |z 1| ≤ |d| := by rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self d)
  have hn : ‖z‖ ≤ |z 0| + |z 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), sq_abs (z 0), sq_abs (z 1),
      mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]
  linarith

/-- **Comparison with dilation**: scaling `K(d) ∖ N` by `1/d` gives a member of `S_I`. -/
theorem smul_mem_classI (hK : IsCapI θ K) (h0 : π / 2 < θ) (hπ : θ < π) {d : ℝ} (hd : 0 < d) :
    d⁻¹ • (Kd θ K d \ nicheI θ K) ∈ classI θ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hπ
    linarith
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  refine ⟨by
    rw [← Set.image_smul]
    exact ((isCompact_Kd hK h0 hπ d).diff (isOpen_nicheI θ K)).image (continuous_const_smul _),
    ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, -⟩ := bounds hK h0 hπ hz.1
    simp only [Hstrip, mem_setOf_eq, PiLp.smul_apply, smul_eq_mul]
    refine ⟨mul_nonneg (inv_nonneg.2 hd.le) h1, ?_⟩
    rw [inv_mul_le_iff₀ hd]; linarith
  · intro t ht
    set Y : ℝ² := outerC θ K t + (d - 1) • wθ θ t with hY
    have hYa : ⟪Y, u (al θ t)⟫ = supportFn K (al θ t) + (d - 1) := by
      rw [hY, inner_add_left, real_inner_smul_left, inner_outerC_u_al hs, inner_wθ_u_al hc]
      ring
    have hYb : ⟪Y, u (be t)⟫ = supportFn K (be t) + (d - 1) := by
      rw [hY, inner_add_left, real_inner_smul_left, inner_outerC_u_be hs, inner_wθ_u_be hc]
      ring
    refine ⟨d⁻¹ • Y, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hαJ : al θ t ∈ Jθ θ := ⟨by unfold al; linarith [ht.1], by unfold al; linarith [ht.2]⟩
    have hβJ : be t ∈ Jθ θ := ⟨by unfold be; linarith [ht.1], by unfold be; linarith [ht.2]⟩
    have hz2 := hz.1.2
    simp only [mem_iInter₂] at hz2
    have hA : ⟪z, u (al θ t)⟫ ≤ supportFn K (al θ t) + (d - 1) := hz2 _ hαJ
    have hB : ⟪z, u (be t)⟫ ≤ supportFn K (be t) + (d - 1) := hz2 _ hβJ
    have hW : ¬ (⟪z, u (al θ t)⟫ < supportFn K (al θ t) - 1 ∧
        ⟪z, u (be t)⟫ < supportFn K (be t) - 1) := fun h =>
      hz.2 (mem_iUnion₂.2 ⟨t, ht, h.1, h.2⟩)
    rw [mem_hallAt_iff_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_left,
      inner_sub_left, inner_sub_left, hYa, hYb]
    have hdi : 0 < d⁻¹ := inv_pos.2 hd
    refine ⟨mul_nonpos_of_nonneg_of_nonpos hdi.le (by linarith),
      mul_nonpos_of_nonneg_of_nonpos hdi.le (by linarith), ?_⟩
    by_contra h
    push_neg at h
    apply hW
    constructor
    · have := h.1
      rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hd] at this
      linarith
    · have := h.2
      rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hd] at this
      linarith

end T2063

open T2063 in
/-- **Comparison with dilation** (proof of Theorem 20.6.3): `V(d) ≤ d² µ*_I` for `d > 0`. -/
theorem dil2063 {θ : ℝ} {K : Set ℝ²} (hK : IsCapI θ K) (h0 : π / 2 < θ) (hπ : θ < π) {d : ℝ}
    (hd : 0 < d) : Vd θ K d ≤ ENNReal.ofReal (d ^ 2) * muI θ := by
  have h := volume_le_muI (smul_mem_classI hK h0 hπ hd)
  rw [Measure.addHaar_smul] at h
  simp only [finrank_euclideanSpace, Fintype.card_fin, inv_pow] at h
  have e : ENNReal.ofReal (d ^ 2) * ENNReal.ofReal |(d ^ 2)⁻¹| = 1 := by
    rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc Vd θ K d = ENNReal.ofReal (d ^ 2) * (ENNReal.ofReal |(d ^ 2)⁻¹| * Vd θ K d) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ ENNReal.ofReal (d ^ 2) * muI θ := by gcongr; exact h

open T2063 in
/-- **Theorem 20.6.3** from the two one-sided derivative bounds: "Since `g(d) = d²M − V(d) ≥ 0`
and `g(1) = 0`, `g'_+(1) ≥ 0 ≥ g'_-(1)`, i.e. `L_e + L_z ≤ 2M ≤ L_e`. So `L_z = 0` and
`L_e = 2M`." -/
theorem thm2063_of (hO : Outer2063) (hI : Inner2063) : Thm2063 := by
  intro θ h0 h1 K hK hg harea hlen
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  set E := Measure.hausdorffMeasure 1 (Eset θ K)
  set Z := Measure.hausdorffMeasure 1 (Zset θ K)
  set M := areaI θ K with hM
  have hMfin : M ≠ ⊤ :=
    ne_top_of_le_ne_top hK.isCompact.measure_lt_top.ne (measure_mono sdiff_subset)
  have hV1 : Vd θ K 1 = M := by rw [Vd, Kd_one hK hθ]; rfl
  set m := M.toReal with hm
  have hMm : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hMfin).symm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hdil : ∀ d : ℝ, 0 < d → Vd θ K d ≤ ENNReal.ofReal (d ^ 2 * m) := by
    intro d hd
    have := dil2063 hK h0 hπ hd
    rwa [← harea, hMm, ← ENNReal.ofReal_mul (by positivity)] at this
  -- `L_e + L_z ≤ 2M`
  have hA : E + Z ≤ 2 * M := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hcfin : c ≠ ⊤ := ne_top_of_lt hc2
    have h2m : 2 * m < c.toReal := by
      have : 2 * M = ENNReal.ofReal (2 * m) := by
        rw [hMm, ENNReal.ofReal_mul (by norm_num)]; simp
      rw [this] at hc1
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hcfin).1 hc1
    have hev := hO θ h0 h1 K hK hg harea hlen c hc2
    have hnear : ∀ᶠ d in 𝓝[>] (1 : ℝ), (d + 1) * m < c.toReal := by
      have : Tendsto (fun d : ℝ => (d + 1) * m) (𝓝[>] 1) (𝓝 ((1 + 1) * m)) :=
        ((continuous_id.add continuous_const).mul continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      exact this.eventually (eventually_lt_nhds (by linarith))
    obtain ⟨d, hd1, hd2, hd3⟩ := (hev.and (hnear.and self_mem_nhdsWithin)).exists
    have hd : (1 : ℝ) < d := hd3
    have key : c * ENNReal.ofReal (d - 1) ≤ ENNReal.ofReal (d ^ 2 * m) - ENNReal.ofReal m := by
      rw [← hMm, ← hV1]; exact hd1.trans (tsub_le_tsub_right (hdil d (by linarith)) _)
    rw [← ENNReal.ofReal_sub _ hm0, ← ENNReal.ofReal_toReal hcfin,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by nlinarith [mul_nonneg (mul_nonneg
        (by linarith : (0:ℝ) ≤ d - 1) (by linarith : (0:ℝ) ≤ d + 1)) hm0])] at key
    nlinarith [mul_lt_mul_of_pos_right hd2 (by linarith : (0:ℝ) < d - 1)]
  -- `2M ≤ L_e`
  have hB : 2 * M ≤ E := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hcfin : c ≠ ⊤ := ne_top_of_lt hc2
    have h2m : c.toReal < 2 * m := by
      have : 2 * M = ENNReal.ofReal (2 * m) := by
        rw [hMm, ENNReal.ofReal_mul (by norm_num)]; simp
      rw [this] at hc2
      exact (ENNReal.toReal_lt_of_lt_ofReal hc2)
    have hev := hI θ h0 h1 K hK hg harea hlen c hc1
    have hnear : ∀ᶠ d in 𝓝[<] (1 : ℝ), c.toReal < (d + 1) * m ∧ 0 < d := by
      have : Tendsto (fun d : ℝ => (d + 1) * m) (𝓝[<] 1) (𝓝 ((1 + 1) * m)) :=
        ((continuous_id.add continuous_const).mul continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      exact (this.eventually (eventually_gt_nhds (by linarith))).and
        (nhdsWithin_le_nhds (eventually_gt_nhds one_pos))
    obtain ⟨d, hd1, ⟨hd2, hd0⟩, hd3⟩ := (hev.and (hnear.and self_mem_nhdsWithin)).exists
    have hd : d < 1 := hd3
    have key : ENNReal.ofReal m - ENNReal.ofReal (d ^ 2 * m) ≤ c * ENNReal.ofReal (1 - d) := by
      rw [← hMm, ← hV1]; exact (tsub_le_tsub_left (hdil d hd0) _).trans hd1
    rw [← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_toReal hcfin,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (by linarith))] at key
    nlinarith [mul_lt_mul_of_pos_right hd2 (by linarith : (0:ℝ) < 1 - d)]
  have hEfin : E ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hMfin) (le_self_add.trans hA)
  refine ⟨?_, le_antisymm (le_self_add.trans hA) hB⟩
  have : E + Z ≤ E + 0 := by rw [add_zero]; exact hA.trans hB
  exact le_antisymm ((ENNReal.add_le_add_iff_left hEfin).1 this) (by simp)

end AngledSofa.Obtuse.PatternI.C2076
