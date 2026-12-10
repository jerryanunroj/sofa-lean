import SofaProof.Obtuse.PatternI.C2063LayA
import SofaProof.Obtuse.PatternI.C2063Null

/-!
# Theorem 20.6.3: the inner layer limit

The proof of Theorem 20.6.3 ("The speed of the boundary"): "Consequently the polar area element
of the added or removed layer, divided by `|d − 1|`, tends to `w(n) dH¹(p)`. The uniform bounds
permit dominated convergence after restricting this layer to the complement of the fixed niche,
once we determine which side of `p` survives on almost every ray." [...] "The floor has speed
zero". For the inward variation we need the upper bound: `V'_-(1)` is at most the length of the
boundary points above the floor whose inner side survives on the ray from `o`. The removed layer
has width at most `(1 − d)/r` if `B(o, r) ⊆ K`, which gives the domination; at a point of the
floor the normal `−e₂` is not in `J`, so the layer there has width `o(1 − d)`; where the inner
side does not survive, the layer lies in `N` up to a point.

## Main statements

* `layerIn2063 : LayerIn2063`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal NNReal

namespace L2063

open A2063 J2063 G2063

variable {θ : ℝ} {K : Set ℝ²}

/-- The inner layer in polar coordinates. -/
def Sin (θ : ℝ) (K : Set ℝ²) (o : ℝ²) (d : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Gset K ∧ p.2 ∈ Ioc (-1 : ℝ) 0 ∧ Psi (gamC K) o p ∈ (K \ Kd θ K d) \ nicheI θ K}

theorem measurableSet_Sin (hK : IsCapI θ K) (hint : (interior K).Nonempty) (o : ℝ²) (d : ℝ) :
    MeasurableSet (Sin θ K o d) := by
  have hne := hK.nonempty
  refine ((measurableSet_Gset hK.isCompact hK.convex hint).preimage measurable_fst).inter
    ((measurableSet_Ioc.preimage measurable_snd).inter ?_)
  refine (((hK.isCompact.isClosed.measurableSet.diff
    (T2063.isClosed_Kd θ K d).measurableSet).diff (isOpen_nicheI θ K).measurableSet)).preimage ?_
  exact (continuous_Psi hK.isCompact hne o).measurable

/-- `V(1) − V(d) ≤ ∫ sec` for `d ≤ 1`: the removed layer is covered by `o`, the image of the
layer coordinates over `G`, and the null image over `I ∖ G`. -/
theorem le_lintegral_sec (hK : IsCapI θ K) (hθ : 0 ≤ θ) {o : ℝ²} (ho : o ∈ interior K)
    {R : ℝ} (hR : ∀ y, ‖gamC K y - o‖ ≤ R) (hπ : θ < π) (d : ℝ) :
    Vd θ K 1 - Vd θ K d ≤ ∫⁻ x, sec (Sin θ K o d) K o x := by
  have hint : (interior K).Nonempty := ⟨o, ho⟩
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hS := measurableSet_Sin hK hint o d
  rw [← lintegral_eq hKc hne o hS]
  change _ ≤ ∫⁻ p in Sin θ K o d,
    ENNReal.ofReal ((1 + p.2) * |⟪gamC K p.1 - o, u (phiM K p.1)⟫|)
  refine le_trans ?_ (volume_image_le (γ := gamC K) (o := o) (φ := phiM K) hS
    (fun p hp => hasDerivAt_of_mem hKc hK.convex hint hp.1)
    (fun p hp => hp.2.1.1))
  have hnull : volume (Psi (gamC K) o '' ((Iarc K \ Gset K) ×ˢ Ioc (-1 : ℝ) 0)) = 0 :=
    N2063.volume_Psi_image_null (N2063.lipschitz_gamC hKc hne) hR
      (volume_Iarc_diff_Gset hKc hK.convex hint)
  have hcov : (K \ Kd θ K d) \ nicheI θ K ⊆ ({o} ∪ Psi (gamC K) o '' Sin θ K o d) ∪
      Psi (gamC K) o '' ((Iarc K \ Gset K) ×ˢ Ioc (-1 : ℝ) 0) := by
    intro z hz
    by_cases hzo : z = o
    · exact Or.inl (Or.inl hzo)
    obtain ⟨p, hpf, t, ht0, ht1, rfl⟩ := ray_exit hKc hK.convex ho hz.1.1 hzo
    obtain ⟨x, hxI, rfl⟩ := frontier_subset hK hθ hπ hint hpf
    have hPsi : Psi (gamC K) o (x, t - 1) = o + t • (gamC K x - o) := by
      simp only [Psi]; ring_nf
    have hs : t - 1 ∈ Ioc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
    by_cases hxG : x ∈ Gset K
    · exact Or.inl (Or.inr ⟨(x, t - 1), ⟨hxG, hs, by rw [hPsi]; exact hz⟩, hPsi⟩)
    · exact Or.inr ⟨(x, t - 1), ⟨⟨hxI, hxG⟩, hs⟩, hPsi⟩
  unfold Vd
  rw [T2063.Kd_one hK hθ]
  calc volume (K \ nicheI θ K) - volume (Kd θ K d \ nicheI θ K)
      ≤ volume ((K \ nicheI θ K) \ (Kd θ K d \ nicheI θ K)) := le_measure_sdiff
    _ ≤ volume ((K \ Kd θ K d) \ nicheI θ K) :=
        measure_mono fun z hz => ⟨⟨hz.1.1, fun h => hz.2 ⟨h, hz.1.2⟩⟩, hz.1.2⟩
    _ ≤ volume (({o} ∪ Psi (gamC K) o '' Sin θ K o d) ∪
          Psi (gamC K) o '' ((Iarc K \ Gset K) ×ˢ Ioc (-1 : ℝ) 0)) := measure_mono hcov
    _ ≤ volume ({o} ∪ Psi (gamC K) o '' Sin θ K o d) +
          volume (Psi (gamC K) o '' ((Iarc K \ Gset K) ×ˢ Ioc (-1 : ℝ) 0)) :=
        measure_union_le _ _
    _ ≤ (volume ({o} : Set ℝ²) + volume (Psi (gamC K) o '' Sin θ K o d)) + 0 := by
        rw [hnull]; gcongr; exact measure_union_le _ _
    _ = volume (Psi (gamC K) o '' Sin θ K o d) := by
        rw [measure_singleton, zero_add, add_zero]

/-- The point `Ψ(x, s)` written as `o + (1 − σ)(γ(x) − o)` with `σ = −s`. -/
theorem Psi_eq_sigma (o : ℝ²) (x s : ℝ) :
    Psi (gamC K) o (x, s) = o + (1 - -s) • (gamC K x - o) := by
  simp only [Psi, sub_neg_eq_add]

theorem Psi_eq_sigma' (o : ℝ²) (x s : ℝ) :
    Psi (gamC K) o (x, s) = gamC K x - (-s) • (gamC K x - o) := by
  rw [Psi_eq, neg_smul, sub_neg_eq_add]

/-- Off `G` the sections are empty. -/
theorem sec_eq_zero {o : ℝ²} {d x : ℝ} (hx : x ∉ Gset K) : sec (Sin θ K o d) K o x = 0 := by
  refine le_antisymm ?_ bot_le
  have := sec_le (K := K) (S := Sin θ K o d) (o := o) (x := x) (a := 0) (b := 0) (c := ⊤)
    fun s hs => absurd hs.1 hx
  rwa [sub_self, ENNReal.ofReal_zero, mul_zero] at this

section Body

variable (hK : IsCapI θ K) {o : ℝ²} (ho : o ∈ interior K) {r : ℝ} (hr : 0 < r)
  (hball : Metric.closedBall o r ⊆ K)
include hK ho hr hball

/-- **The domination**: the section has weight at most `R (1 − d)/r`. -/
theorem sec_le_dom {R : ℝ} (hR : ∀ y, ‖gamC K y - o‖ ≤ R) {d : ℝ} (hd1 : d ≤ 1)
    (hdr : 1 - d ≤ r) (x : ℝ) :
    sec (Sin θ K o d) K o x ≤ ENNReal.ofReal R * ENNReal.ofReal ((1 - d) / r) := by
  have hne := hK.nonempty
  have h := sec_le (K := K) (S := Sin θ K o d) (o := o) (x := x) (a := -((1 - d) / r)) (b := 0)
    (c := ENNReal.ofReal R) fun s hs => ?_
  · rwa [zero_sub, neg_neg] at h
  · obtain ⟨-, ⟨hs1, hs0⟩, hz⟩ := hs
    have hσ := dom hK hr hball hd1 hdr (gamC_mem hK.isCompact hne hK.convex x)
      (σ := -s) (by linarith) (by linarith) (by rw [← Psi_eq_sigma]; exact hz.1.2)
    refine ⟨⟨by linarith, hs0⟩, ENNReal.ofReal_le_ofReal ?_⟩
    have h1 : |⟪gamC K x - o, u (phiM K x)⟫| ≤ R := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_u, mul_one]; exact hR x
    have h2 : 0 ≤ |⟪gamC K x - o, u (phiM K x)⟫| := abs_nonneg _
    show (1 + s) * |⟪gamC K x - o, u (phiM K x)⟫| ≤ R
    nlinarith

/-- **The width at a point with fast normals**: if the normals in `J` of `γ(x)` have speed
above `b`, the section has weight at most `w (1 − d)/b` for `d < 1` close to `1`. -/
theorem sec_le_fast {x : ℝ} (hx : x ∈ Gset K) {b : ℝ} (hb : 0 < b)
    (hu : ∀ ψ ∈ Jθ θ, gamC K x ∈ edge K ψ → b < ⟪gamC K x - o, u ψ⟫) :
    ∃ δ > 0, ∀ d, 1 - δ < d → d < 1 → sec (Sin θ K o d) K o x ≤
      ENNReal.ofReal ⟪gamC K x - o, u (phiM K x)⟫ * ENNReal.ofReal ((1 - d) / b) := by
  have hne := hK.nonempty
  have hint : (interior K).Nonempty := ⟨o, ho⟩
  have hxK := gamC_mem hK.isCompact hne hK.convex x
  obtain ⟨σ₀, hσ₀, hin⟩ := in_mem hK ho hxK hb hu
  have hw0 : 0 < ⟪gamC K x - o, u (phiM K x)⟫ :=
    speed_pos hK.isCompact hK.convex hint ho (Gset_subset_Iarc hx)
  refine ⟨min r (r * σ₀), lt_min hr (by positivity), fun d hd1 hd2 => ?_⟩
  have hdr : 1 - d ≤ r := by linarith [min_le_left r (r * σ₀)]
  have hdσ : (1 - d) / r < σ₀ := by
    rw [div_lt_iff₀ hr]; linarith [min_le_right r (r * σ₀)]
  have h := sec_le (K := K) (S := Sin θ K o d) (o := o) (x := x) (a := -((1 - d) / b)) (b := 0)
    (c := ENNReal.ofReal ⟪gamC K x - o, u (phiM K x)⟫) fun s hs => ?_
  · rwa [zero_sub, neg_neg] at h
  · obtain ⟨-, ⟨hs1, hs0⟩, hz⟩ := hs
    have hnot : o + (1 - -s) • (gamC K x - o) ∉ Kd θ K d := by
      rw [← Psi_eq_sigma]; exact hz.1.2
    have hσ := dom hK hr hball hd2.le hdr hxK (σ := -s) (by linarith) (by linarith) hnot
    have hlt : -s < (1 - d) / b := by
      by_contra hc
      exact hnot (hin d (-s) (by linarith) (by linarith) (by linarith) (not_lt.1 hc))
    refine ⟨⟨by linarith, hs0⟩, ENNReal.ofReal_le_ofReal ?_⟩
    show (1 + s) * |⟪gamC K x - o, u (phiM K x)⟫| ≤ _
    rw [abs_of_pos hw0]
    nlinarith

/-- **Where the inner side does not survive**, the section is null for `d < 1` close to `1`. -/
theorem sec_eq_zero_of_niche {x : ℝ}
    (hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), gamC K x - σ • (gamC K x - o) ∈ nicheI θ K) :
    ∃ δ > 0, ∀ d, 1 - δ < d → d < 1 → sec (Sin θ K o d) K o x = 0 := by
  have hne := hK.nonempty
  have hxK := gamC_mem hK.isCompact hne hK.convex x
  obtain ⟨s₁, hs₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hs₁' : 0 < s₁ := hs₁
  refine ⟨min r (r * s₁), lt_min hr (by positivity), fun d hd1 hd2 => ?_⟩
  have hdr : 1 - d ≤ r := by linarith [min_le_left r (r * s₁)]
  have hds : (1 - d) / r < s₁ := by
    rw [div_lt_iff₀ hr]; linarith [min_le_right r (r * s₁)]
  refine le_antisymm ?_ bot_le
  have h := sec_le (K := K) (S := Sin θ K o d) (o := o) (x := x) (a := 0) (b := 0) (c := ⊤)
    fun s hs => ?_
  · rwa [sub_self, ENNReal.ofReal_zero, mul_zero] at h
  · obtain ⟨-, ⟨hs1, hs0⟩, hz⟩ := hs
    have hnot : o + (1 - -s) • (gamC K x - o) ∉ Kd θ K d := by
      rw [← Psi_eq_sigma]; exact hz.1.2
    have hσ := dom hK hr hball hd2.le hdr hxK (σ := -s) (by linarith) (by linarith) hnot
    refine ⟨⟨?_, hs0⟩, le_top⟩
    by_contra hc
    have hpos : 0 < -s := by linarith [not_le.1 hc]
    apply hz.2
    rw [Psi_eq_sigma']
    exact hsub ⟨hpos, by linarith⟩

end Body

theorem limsup_le_of_forall {u : ℕ → ℝ≥0∞} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → limsup u atTop ≤ ENNReal.ofReal (a + ε)) (ha : 0 ≤ a) :
    limsup u atTop ≤ ENNReal.ofReal a := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have := h ε hε
  rwa [ENNReal.ofReal_add ha ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] at this

/-- **The inner layer limit** (proof of Theorem 20.6.3): for every `c` above the length of the
boundary points above the floor whose inner side survives on the ray from `o`,
`V(1) − V(d) ≤ c (1 − d)` for `d < 1` close to `1`. -/
theorem layerIn2063 : LayerIn2063 := by
  intro θ h0 h1 K hK hg harea hlen
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  obtain ⟨o, ho⟩ := interior_nonempty hK h0 hπ harea
  have hint : (interior K).Nonempty := ⟨o, ho⟩
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hcv := hK.convex
  refine ⟨o, ho, fun c hc => ?_⟩
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.closedBall o r ⊆ K := by
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ho)
    exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hb⟩
  obtain ⟨R, hRK⟩ := hKc.isBounded.subset_closedBall o
  have hR : ∀ y, ‖gamC K y - o‖ ≤ R := fun y => by
    have := hRK (gamC_mem hKc hne hcv y)
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  by_contra hcon
  have hfr : ∃ᶠ d in 𝓝[<] (1 : ℝ), d ∈ Ioo (1 - r) 1 ∧
      c * ENNReal.ofReal (1 - d) < Vd θ K 1 - Vd θ K d :=
    ((Filter.not_eventually.1 hcon).and_eventually (Ioo_mem_nhdsLT (by linarith))).mono
      fun d h => ⟨h.2, not_le.1 h.1⟩
  obtain ⟨dn, hdn, hP⟩ := exists_seq_forall_of_frequently hfr
  set f : ℕ → ℝ → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (1 / (1 - dn n)) * sec (Sin θ K o (dn n)) K o x with hf
  have hsm : ∀ n, Measurable (sec (Sin θ K o (dn n)) K o) := fun n =>
    measurable_sec hKc hne o (measurableSet_Sin hK hint o (dn n))
  have hfm : ∀ n, Measurable (f n) := fun n => (hsm n).const_mul _
  -- each integral is above `c`
  have hI : ∀ n, c < ∫⁻ x, f n x := by
    intro n
    obtain ⟨⟨hd0, hd1⟩, hlt⟩ := hP n
    have hpos : 0 < 1 - dn n := by linarith
    rw [lintegral_const_mul _ (hsm n)]
    have hk0 : ENNReal.ofReal (1 / (1 - dn n)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    calc c = ENNReal.ofReal (1 / (1 - dn n)) * (c * ENNReal.ofReal (1 - dn n)) := by
          rw [mul_comm c, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            one_div_mul_cancel hpos.ne', ENNReal.ofReal_one, one_mul]
      _ < ENNReal.ofReal (1 / (1 - dn n)) * (Vd θ K 1 - Vd θ K (dn n)) :=
          ENNReal.mul_lt_mul_right hk0 ENNReal.ofReal_ne_top hlt
      _ ≤ ENNReal.ofReal (1 / (1 - dn n)) * ∫⁻ x, sec (Sin θ K o (dn n)) K o x := by
          gcongr; exact le_lintegral_sec hK hθ0 ho hR hπ (dn n)
  -- the domination
  set g : ℝ → ℝ≥0∞ := (Gset K).indicator fun _ => ENNReal.ofReal (R / r) with hg
  have hdom : ∀ n x, f n x ≤ g x := by
    intro n x
    obtain ⟨⟨hd0, hd1⟩, -⟩ := hP n
    have hpos : 0 < 1 - dn n := by linarith
    by_cases hx : x ∈ Gset K
    · rw [hg, indicator_of_mem hx]
      calc f n x ≤ ENNReal.ofReal (1 / (1 - dn n)) *
            (ENNReal.ofReal R * ENNReal.ofReal ((1 - dn n) / r)) := by
            simp only [hf]; gcongr
            exact sec_le_dom hK ho hr hball hR hd1.le (by linarith) x
        _ = ENNReal.ofReal (R / r) := by
            have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
            rw [← ENNReal.ofReal_mul hR0, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp
    · simp only [hf, sec_eq_zero hx, mul_zero]; exact bot_le
  have hgfin : ∫⁻ x, g x ≠ ⊤ := by
    rw [hg, lintegral_indicator_const (measurableSet_Gset hKc hcv hint)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (volume_Iarc_ne_top hKc hne) (measure_mono (Gset_subset_Iarc)))
  -- eventually along the sequence
  have hseq : ∀ δ > 0, ∀ᶠ n in atTop, 1 - δ < dn n ∧ dn n < 1 := fun δ hδ => by
    filter_upwards [hdn (Ioo_mem_nhdsLT (by linarith : 1 - δ < (1 : ℝ)))] with n hn
    exact hn
  -- the pointwise bound at fast points: `limsup ≤ w / b`
  have hfast : ∀ x ∈ Gset K, ∀ b > 0,
      (∀ ψ ∈ Jθ θ, gamC K x ∈ edge K ψ → b < ⟪gamC K x - o, u ψ⟫) →
      limsup (fun n => f n x) atTop ≤ ENNReal.ofReal (⟪gamC K x - o, u (phiM K x)⟫ / b) := by
    intro x hx b hb hu
    obtain ⟨δ, hδ, hsec⟩ := sec_le_fast hK ho hr hball hx hb hu
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hseq δ hδ] with n hn
    have hpos : 0 < 1 - dn n := by linarith [hn.2]
    have hw0 : 0 < ⟪gamC K x - o, u (phiM K x)⟫ :=
      speed_pos hKc hcv hint ho (Gset_subset_Iarc hx)
    calc f n x ≤ ENNReal.ofReal (1 / (1 - dn n)) *
          (ENNReal.ofReal ⟪gamC K x - o, u (phiM K x)⟫ * ENNReal.ofReal ((1 - dn n) / b)) := by
          simp only [hf]; gcongr; exact hsec (dn n) hn.1 hn.2
      _ = _ := by
          rw [← ENNReal.ofReal_mul hw0.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  -- `limsup ≤ 1` on `G`
  have hle1 : ∀ x ∈ Gset K, limsup (fun n => f n x) atTop ≤ 1 := by
    intro x hx
    have hw0 : 0 < ⟪gamC K x - o, u (phiM K x)⟫ :=
      speed_pos hKc hcv hint ho (Gset_subset_Iarc hx)
    rw [← ENNReal.ofReal_one]
    refine limsup_le_of_forall (fun ε hε => ?_) zero_le_one
    have hb : 0 < ⟪gamC K x - o, u (phiM K x)⟫ / (1 + ε) := by positivity
    refine (hfast x hx _ hb fun ψ _ hψ => ?_).trans (le_of_eq ?_)
    · rw [normal_of_mem hKc hcv hint hx hψ, div_lt_iff₀ (by linarith)]
      nlinarith
    · congr 1; field_simp
  -- `limsup = 0` unless `γ(x)` is above the floor with its inner side surviving
  have hzero : ∀ x ∈ Gset K, ¬ (gamC K x ∈ inSide θ K o) →
      limsup (fun n => f n x) atTop ≤ 0 := by
    intro x hx hxin
    have hxI := Gset_subset_Iarc hx
    have hxK := gamC_mem hKc hne hcv x
    have hw0 : 0 < ⟪gamC K x - o, u (phiM K x)⟫ := speed_pos hKc hcv hint ho hxI
    rcases (hK.subset hxK).1.eq_or_lt with h0' | h0'
    · -- the floor
      rw [← ENNReal.ofReal_zero]
      refine limsup_le_of_forall (fun ε hε => ?_) le_rfl
      have hb : 0 < ⟪gamC K x - o, u (phiM K x)⟫ / ε := by positivity
      refine (hfast x hx _ hb fun ψ hψJ hψ => ?_).trans (le_of_eq ?_)
      · exfalso
        have e1 := normal_of_mem hKc hcv hint hx hψ
        have e2 := normal_of_mem hKc hcv hint hx (floor_edge hK hxK h0'.symm)
        exact u_ne_of_mem_J hπ hψJ (e1.trans e2.symm)
      · congr 1; field_simp; ring
    · -- above the floor: the inner side is eventually in `N`
      have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), gamC K x - σ • (gamC K x - o) ∈ nicheI θ K := by
        by_contra hc
        exact hxin ⟨mem_frontier hKc hcv hint hxI, h0', hc⟩
      obtain ⟨δ, hδ, hsec⟩ := sec_eq_zero_of_niche hK ho hr hball hev
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hseq δ hδ] with n hn
      simp only [hf, hsec (dn n) hn.1 hn.2, mul_zero]; exact le_rfl
  -- conclude with reverse Fatou
  set φ : ℝ → ℝ≥0∞ := fun x => limsup (fun n => f n x) atTop with hφ
  have hφm : Measurable φ := Measurable.limsup hfm
  set T := {x | 0 < φ x} with hT
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hφm
  have hφ0 : ∀ x ∉ Gset K, φ x ≤ 0 := fun x hx => by
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
    simp only [hf, sec_eq_zero hx, mul_zero]; exact le_rfl
  have hTG : T ⊆ Gset K := fun x hx => by
    by_contra h; exact absurd (hφ0 x h) (not_le.2 hx)
  have hTin : gamC K '' T ⊆ inSide θ K o := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra h; exact absurd (hzero x (hTG hx) h) (not_le.2 hx)
  have hφT : ∀ x, φ x ≤ T.indicator 1 x := fun x => by
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]; exact hle1 x (hTG hx)
    · rw [indicator_of_notMem hx]; exact not_lt.1 hx
  have hTI : T ⊆ Iarc K := hTG.trans Gset_subset_Iarc
  have hbound : c ≤ Measure.hausdorffMeasure 1 (inSide θ K o) := by
    calc c ≤ limsup (fun n => ∫⁻ x, f n x) atTop :=
          le_limsup_of_frequently_le' (Frequently.of_forall fun n => (hI n).le)
      _ ≤ ∫⁻ x, φ x := limsup_lintegral_le g hfm (fun n => ae_of_all _ (hdom n)) hgfin
      _ ≤ ∫⁻ x, T.indicator 1 x := lintegral_mono hφT
      _ = volume T := lintegral_indicator_one hTm
      _ = Measure.hausdorffMeasure 1 (gamC K '' T) :=
          (hausdorff_image_eq hKc hcv hint hTm hTI).symm
      _ ≤ Measure.hausdorffMeasure 1 (inSide θ K o) := measure_mono hTin
  exact absurd hc (not_lt.2 hbound)

end L2063

end AngledSofa.Obtuse.PatternI.C2076
