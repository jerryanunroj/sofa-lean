import SofaProof.Obtuse.PatternI.C2077Prop2072
import SofaProof.Obtuse.PatternI.C2071
import SofaProof.Acute.Conc96Core

/-!
# The first floor width in the proof of Theorem 20.7.5 (`Floor2075`)

The printed argument: "First, `w_p ≥ min_{0≤t≤δ} {sec(δ − t) + tan(t/2)}`. Otherwise `w_p < D`.
The inner walls meet the floor at `R₀(t)`, `L₀(t)` of Proposition 19.1.2, with `R₀ − L₀` of the
sign of `q₂`. At zero the limiting difference `V_{R,1} − D − T_{L,1}` is negative. Thus `q₂ < 0`
just after zero. By (20.6) and absolute continuity of both contact arcs in the interior, the
contacts stay at `p`, `T_L` until `q₂` returns to zero. But with these contacts and `h = p₂` we
have `R₀(t) − L₀(t) = w_p + h cot(θ − t) − sec(δ − t) − tan(t/2) < 0` (`0 < t ≤ δ`). Thus `p`
still supports at the horizontal normal `α(δ)`, contrary to `r₁ > p₁`."

We reduce `Floor2075` to one named step, `Contact2075`, the sentence "By (20.6) and absolute
continuity of both contact arcs in the interior, the contacts stay at `p`, `T_L` until `q₂`
returns to zero": if `q₂ < 0` on `(0, t₁)`, then `p ∈ e_K(α(t))` and `T_L ∈ e_K(β(t))` for
`0 < t < t₁`. Everything else is proved here.

* "Thus `q₂ < 0` just after zero" (`neg_near_zero`): `q₂ s = (a − 1) sin t + (b − 1) sin(θ − t)`
  (Lemma 2.4.2), and `q₂ s / t → (a(0) − 1) + b'(0⁺) s` with `b'(0⁺) = m⁺_K(π/2) ≤ −T_{L,1}`.
  Since `a(0) = p · u_α(0) = p₁ s + h c`, the limit is at most `s(w_p − D) + hc < 0`. (The
  printed limiting difference uses `V_{R,1}`; testing the face at `p` instead gives the same
  sign.)
* With the contacts at `p`, `T_L`, `q₂ s = sin t sin(θ − t) (w_p + h cot(θ − t) − sec(δ − t) −
  tan(t/2))` (`cornerH_contacts`), which is negative for `0 < t ≤ δ` when `w_p` is below the
  minimum. So the first return of `q₂` to zero would come after `δ`, and the contact `p` persists
  to `α(δ) = 0`, contradicting `r = p + u_α(u) ∈ K` with `r₁ > p₁`.

## Main statements

* `Contact2075`: the contact step, as a named `Prop`.
* `floor2075_of`: `Floor2075` from `Contact2075`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-- **The contacts stay at `p`, `T_L`** (proof of Theorem 20.7.5): "By (20.6) and absolute
continuity of both contact arcs in the interior, the contacts stay at `p`, `T_L` until `q₂`
returns to zero." Here `p = v⁺_K(α(0))` is the upper end of the `α(0)`-atom and
`T_L = (T_{L,1}, 1)` the left end of the top edge: if `q₂ < 0` on `(0, t₁)`, then `p` lies on the
faces `e_K(α(t))` and `T_L` on the faces `e_K(β(t))` for `0 < t < t₁`. -/
def Contact2075 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ (K S : Set ℝ²) (u₀ : ℝ), Atom2075 θ K S u₀ →
    ∀ t₁ : ℝ, 0 < t₁ → t₁ ≤ θ → (∀ t ∈ Ioo 0 t₁, cornerH θ K t < 0) →
      ∀ t ∈ Ioo 0 t₁, vtxP K (al θ 0) ∈ edge K (al θ t) ∧ (!₂[topL K, 1] : ℝ²) ∈ edge K (be t)

namespace F2075

variable {θ : ℝ} {K : Set ℝ²}

theorem tan_half_mul_sin {x : ℝ} (hc : cos (x / 2) ≠ 0) : tan (x / 2) * sin x = 1 - cos x := by
  have h2 : x = 2 * (x / 2) := by ring
  conv_rhs => rw [h2, cos_two_mul]
  conv_lhs => rw [h2, sin_two_mul]
  rw [tan_eq_sin_div_cos]
  field_simp
  nlinarith [sin_sq_add_cos_sq (x / 2)]

/-- The right end `b'(0⁺) = m⁺_K(π/2)` of the top face is at most `−T_{L,1}`. -/
theorem edgeMax_top_le (hK : IsCapI θ K) : edgeMax K (π / 2) ≤ -topL K := by
  have hKc := hK.isCompact
  have hP := vtxP_mem_edge hKc hK.nonempty (π / 2)
  have hv : ⟪vtxP K (π / 2), v (π / 2)⟫ = edgeMax K (π / 2) := inner_vtxP_v K _
  have h1 : vtxP K (π / 2) 1 = 1 := by
    have := hP.2
    change ⟪vtxP K (π / 2), u (π / 2)⟫ = supportFn K (π / 2) at this
    rwa [inner_u_pi_div_two, hK.supp_top] at this
  have hmem : (!₂[vtxP K (π / 2) 0, 1] : ℝ²) ∈ K := by
    have e : vtxP K (π / 2) = !₂[vtxP K (π / 2) 0, 1] := by
      ext i; fin_cases i <;> simp [h1]
    rw [← e]; exact hP.1
  have hL : topL K ≤ vtxP K (π / 2) 0 := P2052.sliceL_le hKc hmem
  rw [← hv, inner_eq]
  simp only [v_coord_zero, v_coord_one, sin_pi_div_two, cos_pi_div_two]
  linarith

theorem continuous_cornerH (hK : IsCapI θ K) : Continuous (cornerH θ K) := by
  have h := Conc96.continuous_innerC hK.isCompact hK.nonempty θ
  exact ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).comp h

/-- "Thus `q₂ < 0` just after zero." -/
theorem neg_near_zero (h0 : π / 2 < θ) (hπ : θ < π) (hK : IsCapI θ K) {p : ℝ²}
    (hpe : p ∈ edge K (al θ 0)) (hh : 0 < p 1) (hw : p 0 - topL K < 1 / sin θ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), cornerH θ K t < 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hc1 : 1 + cos θ ≠ 0 := by
    have := P2052.neg_one_lt_cos h0 hπ; linarith
  have hKc := hK.isCompact
  have hKne := hK.nonempty
  -- the limit of `q₂ s / t`
  set a := fun t => supportFn K (al θ t) with ha
  set b := fun t => supportFn K (be t) with hb
  have hac : Continuous a := by
    have := continuous_supportFn hKc hKne
    exact this.comp (by unfold al; fun_prop)
  have hb0 : b 0 = 1 := by simp only [hb, be, zero_add, hK.supp_top]
  have hbd : HasDerivWithinAt b (edgeMax K (π / 2) * 1) (Ioi 0) 0 := by
    have h1 := hasDerivWithinAt_supportFn_Ioi hKc hKne (π / 2)
    have h2 : HasDerivAt (fun t : ℝ => t + π / 2) 1 0 := (hasDerivAt_id 0).add_const _
    have h3 := h1.comp_of_eq (x := 0) h2.hasDerivWithinAt
      (fun t (ht : 0 < t) => show π / 2 < t + π / 2 by linarith) (by ring)
    have e : b = supportFn K ∘ (fun t : ℝ => t + π / 2) := by
      funext t; simp only [hb, be, Function.comp_apply]
    rw [e]; exact h3
  have hbs : Tendsto (fun t => (b t - 1) / t) (𝓝[>] 0) (𝓝 (edgeMax K (π / 2))) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).1 hbd
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards with t
    rw [slope_def_field, hb0, sub_zero]
  have hsin : Tendsto (fun t => sin t / t) (𝓝[>] 0) (𝓝 1) := by
    have := (hasDerivAt_sin 0).hasDerivWithinAt (s := Ioi 0)
    have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).1 this
    rw [cos_zero] at h
    refine h.congr' ?_
    filter_upwards with t
    rw [slope_def_field, sin_zero, sub_zero, sub_zero]
  have haT : Tendsto (fun t => a t - 1) (𝓝[>] 0) (𝓝 (a 0 - 1)) :=
    ((hac.tendsto 0).sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have hsT : Tendsto (fun t => sin (θ - t)) (𝓝[>] 0) (𝓝 (sin (θ - 0))) :=
    ((continuous_sin.comp (continuous_const.sub continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim := (haT.mul hsin).add (hbs.mul hsT)
  -- the limit is negative
  have ha0 : a 0 = p 0 * sin θ + p 1 * cos θ := by
    simp only [ha]; rw [← hpe.2]; exact P2052.inner_al0 θ p
  have hneg : (a 0 - 1) * 1 + edgeMax K (π / 2) * sin (θ - 0) < 0 := by
    rw [sub_zero, ha0]
    have hm := edgeMax_top_le hK
    have hw' : (p 0 - topL K) * sin θ < 1 := by rwa [lt_div_iff₀ hs] at hw
    nlinarith [mul_le_mul_of_nonneg_right hm hs.le, mul_neg_of_pos_of_neg hh hc]
  filter_upwards [(hlim.eventually (gt_mem_nhds hneg)), self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  have e := C2071.cornerH_mul_sin hs.ne' hc1 K t
  have key : cornerH θ K t * sin θ / t =
      (a t - 1) * (sin t / t) + (b t - 1) / t * sin (θ - t) := by
    rw [e]; simp only [ha, hb]; field_simp
  have : cornerH θ K t * sin θ / t < 0 := by rw [key]; exact ht
  have h2 : cornerH θ K t * sin θ < 0 := by
    rcases div_neg_iff.1 this with h | h
    · linarith [h.2]
    · exact h.1
  by_contra hq
  push Not at hq
  nlinarith

/-- With the contacts at `p` and `T_L`, `q₂ s` is negative for `0 < t ≤ δ` when `w_p` is below
`sec(δ − t) + tan(t/2)`. -/
theorem cornerH_contacts (h0 : π / 2 < θ) (hπ : θ < π) {p : ℝ²} {t : ℝ}
    (ht0 : 0 < t) (htδ : t ≤ θ - π / 2) (hh : 0 < p 1)
    (hpa : supportFn K (al θ t) = ⟪p, u (al θ t)⟫)
    (hTb : supportFn K (be t) = ⟪(!₂[topL K, 1] : ℝ²), u (be t)⟫)
    (hw : p 0 - topL K < 1 / cos (θ - π / 2 - t) + tan (t / 2)) : cornerH θ K t < 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc1 : 1 + cos θ ≠ 0 := by
    have := P2052.neg_one_lt_cos h0 hπ; linarith
  have e := C2071.cornerH_mul_sin hs.ne' hc1 K t
  rw [hpa, hTb, L2066.inner_al, L2066.inner_be] at e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at e
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hcδ : cos (θ - π / 2 - t) = sin (θ - t) := by
    rw [show θ - π / 2 - t = θ - t - π / 2 by ring, cos_sub_pi_div_two]
  have hτ : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hκ : cos (θ - t) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hch : cos (t / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
  have htan := tan_half_mul_sin hch
  rw [hcδ] at hw
  have hw2 : (p 0 - topL K) * (sin t * sin (θ - t)) <
      sin t + (1 - cos t) * sin (θ - t) := by
    have := mul_lt_mul_of_pos_right hw (mul_pos hst hτ)
    have e1 : (1 / sin (θ - t) + tan (t / 2)) * (sin t * sin (θ - t)) =
        sin t + tan (t / 2) * sin t * sin (θ - t) := by field_simp
    rw [e1, htan] at this
    exact this
  have hq : cornerH θ K t * sin θ < 0 := by
    rw [e]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hh.le hst.le) hκ]
  by_contra hq'
  push Not at hq'
  nlinarith

end F2075

open F2075 in
/-- **The first floor width** (`Floor2075`) from the contact step `Contact2075`. -/
theorem floor2075_of (hC : Contact2075) : Floor2075 := by
  intro θ h0 h1 K S u₀ hA
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hK := hA.unsep.cap
  have hKc := hK.isCompact
  have hKne := hK.nonempty
  set p := vtxP K (al θ 0) with hp
  set δ := θ - π / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hu := hA.mem
  have hpe : p ∈ edge K (al θ 0) := vtxP_mem_edge hKc hKne _
  by_contra hcon
  push Not at hcon
  -- `w_p < D`
  have hwD : p 0 - topL K < 1 / sin θ := by
    have := hcon 0 ⟨le_rfl, hδ0.le⟩
    rwa [sub_zero, zero_div, tan_zero, add_zero, hδ, cos_sub_pi_div_two] at this
  -- the first return of `q₂` to zero
  set Dset := {t ∈ Icc 0 δ | ∀ s ∈ Ioo 0 t, cornerH θ K s < 0} with hD
  have hDb : BddAbove Dset := ⟨δ, fun t ht => ht.1.2⟩
  have hDne : Dset.Nonempty := ⟨0, ⟨le_rfl, hδ0.le⟩, fun s hs => absurd hs.2 (not_lt.2 hs.1.le)⟩
  set T := sSup Dset with hT
  have hTδ : T ≤ δ := csSup_le hDne fun t ht => ht.1.2
  obtain ⟨ε, hε, hεq⟩ : ∃ ε > 0, ∀ s ∈ Ioo 0 ε, cornerH θ K s < 0 := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (neg_near_zero h0 hπ hK hpe hA.high hwD))
    refine ⟨ε, hε, fun s hs => h ?_ hs.1⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
  have hmin : min ε δ ∈ Dset :=
    ⟨⟨le_min hε.le hδ0.le, min_le_right _ _⟩, fun s hs => hεq s ⟨hs.1, hs.2.trans_le
      (min_le_left _ _)⟩⟩
  have hT0 : 0 < T := (lt_min hε hδ0).trans_le (le_csSup hDb hmin)
  have hqT : ∀ s ∈ Ioo 0 T, cornerH θ K s < 0 := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup hDne hs.2
    exact ht.2 s ⟨hs.1, hst⟩
  have hcont := hC θ h0 h1 K S u₀ hA T hT0 (by linarith) hqT
  -- the contacts persist at `T`
  have hTcl : T ∈ closure (Ioo 0 T) := by
    rw [closure_Ioo hT0.ne]; exact ⟨hT0.le, le_rfl⟩
  have hsupp := continuous_supportFn hKc hKne
  have hpaT : supportFn K (al θ T) = ⟪p, u (al θ T)⟫ := by
    have hcl : IsClosed {t : ℝ | supportFn K (al θ t) = ⟪p, u (al θ t)⟫} :=
      isClosed_eq (hsupp.comp (by unfold al; fun_prop))
        (by simp only [L2066.inner_al]; fun_prop)
    exact hcl.closure_subset_iff.2 (fun t ht => ((hcont t ht).1.2).symm) hTcl
  have hTbT : supportFn K (be T) = ⟪(!₂[topL K, 1] : ℝ²), u (be T)⟫ := by
    have hcl : IsClosed {t : ℝ | supportFn K (be t) = ⟪(!₂[topL K, 1] : ℝ²), u (be t)⟫} :=
      isClosed_eq (hsupp.comp (by unfold be; fun_prop))
        (by simp only [L2066.inner_be]; fun_prop)
    exact hcl.closure_subset_iff.2 (fun t ht => ((hcont t ht).2.2).symm) hTcl
  rcases lt_or_eq_of_le hTδ with hlt | heq
  · -- `q₂(T) < 0`, so `q₂ < 0` a little beyond `T`
    have hqT' := cornerH_contacts h0 hπ hT0 hTδ hA.high hpaT hTbT (hcon T ⟨hT0.le, hTδ⟩)
    obtain ⟨η, hη, hηq⟩ := Metric.eventually_nhds_iff.1
      ((continuous_cornerH hK).continuousAt.eventually (gt_mem_nhds hqT'))
    have hmem : min (T + η / 2) δ ∈ Dset := by
      refine ⟨⟨by positivity, min_le_right _ _⟩, fun s hs => ?_⟩
      rcases lt_or_ge s T with h | h
      · exact hqT s ⟨hs.1, h⟩
      · apply hηq
        rw [Real.dist_eq, abs_lt]
        constructor
        · linarith
        · linarith [hs.2.trans_le (min_le_left _ _)]
    have := le_csSup hDb hmem
    have : T < min (T + η / 2) δ := lt_min (by linarith) hlt
    linarith
  · -- `p` still supports at `α(δ)`, contrary to `r₁ > p₁`
    have hrK : p + u (al θ u₀) ∈ K :=
      edge_subset K _ (by rw [hA.chord]; exact mem_singleton _)
    have htest := le_supportFn hKc hrK (al θ T)
    rw [hpaT, inner_add_left, inner_u_u_cos] at htest
    have e : al θ T - al θ u₀ = δ - u₀ := by rw [heq]; unfold al; ring
    rw [e] at htest
    have hcpos : 0 < cos (δ - u₀) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hu.2], by linarith [hu.1]⟩
    linarith

end AngledSofa.Obtuse.PatternI.C2076
