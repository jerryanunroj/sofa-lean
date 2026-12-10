import SofaProof.Obtuse.PatternI.S1959Main
import SofaProof.Obtuse.PatternI.S1959Descent
import SofaProof.Obtuse.PatternI.C2076ArmsMain

/-!
# Lemma 19.5.2 (early sign changes)

`lem1952_of` proves **Lemma 19.5.2**, `φ_F ≤ t*` and `θ − χ_G ≤ t*`, from the kinematic
equations (19.5) (`C2076.kin195`) and the end values `F(0) = G(θ) = c/s²` of a regular cap
(`Eq1913`, from (19.3)). Following the paper: on `[0, φ_F)` we have `F < 0 ≤ G` by (P0) and
`ρ_α = 0`, so `−F` starts at `u/s²` and descends at least at speed `(1 + u|F|)/s`; the descent
comparison `lt_tStar_of_descent` bounds the time. Reflection gives the other bound.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set MeasureTheory AngledSofa.Acute AngledSofa.Obtuse

variable {θ : ℝ}

/-- The end values `F(0) = G(θ) = c/s²` of a regular cap (Section 19.1, from (19.3)). -/
def Eq1913 (θ : ℝ) : Prop :=
  ∀ K : Set ℝ², IsRegularCapI θ K →
    armF θ K 0 = cos θ / sin θ ^ 2 ∧ armG θ K θ = cos θ / sin θ ^ 2

/-- **Lemma 19.5.2** from (19.5) and the end values (19.3). -/
theorem lem1952_of (hθ1 : π / 2 < θ) (hθπ : θ < π) (h13 : Eq1913 θ) : Lem1952 θ := by
  intro K hK φF χG hZ
  have hs : 0 < sin θ := sin_pos_of_obtuse hθ1 hθπ
  have hu : 0 < |cos θ| := abs_cos_pos_of_obtuse hθ1 hθπ
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith [pi_pos])
  have hcu : cos θ = -|cos θ| := by rw [abs_of_neg hc]; ring
  have hsu : sin θ ^ 2 + |cos θ| ^ 2 = 1 := by rw [sq_abs]; exact sin_sq_add_cos_sq θ
  have htu := tStarI_le hθ1 hθπ
  have hud := abs_cos_lt_delta hθ1 hθπ
  have htS : tStarI θ = -(2 * sin θ / |cos θ|) * Real.log (sin θ) := rfl
  obtain ⟨hFc, hGc, hρa, hρb, hFeq, hGeq⟩ := C2076.kin195 θ hθ1 hθπ K hK.regular
  obtain ⟨hF0, hGθ⟩ := h13 K hK.regular
  have hTθ : tStarI θ ≤ θ := by linarith
  have hT0 : 0 ≤ tStarI θ := by
    have : Real.log (sin θ) ≤ 0 := Real.log_nonpos hs.le (sin_le_one θ)
    rw [htS]; have : 0 ≤ 2 * sin θ / |cos θ| := by positivity
    nlinarith
  -- the differences of the arms (19.5)
  have hFi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ θ → IntervalIntegrable
      (fun x => (1 + armG θ K x + cos θ * armF θ K x - rhoAl θ K x) / sin θ) volume a b := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc 0 θ := Icc_subset_Icc ha hb
    have h1 : IntervalIntegrable (fun x => 1 + armG θ K x + cos θ * armF θ K x) volume a b :=
      (continuousOn_const.add (hGc.mono hsub) |>.add
        (continuousOn_const.mul (hFc.mono hsub))).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (rhoAl θ K) volume a b :=
      hρa.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact hsub)
    exact (h1.sub h2).div_const _
  have hGi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ θ → IntervalIntegrable
      (fun x => (-1 - armF θ K x - cos θ * armG θ K x + rhoBe K x) / sin θ) volume a b := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc 0 θ := Icc_subset_Icc ha hb
    have h1 : IntervalIntegrable (fun x => -1 - armF θ K x - cos θ * armG θ K x) volume a b :=
      (continuousOn_const.sub (hFc.mono hsub) |>.sub
        (continuousOn_const.mul (hGc.mono hsub))).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (rhoBe K) volume a b :=
      hρb.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact hsub)
    exact (h1.add h2).div_const _
  have hFdiff : ∀ a b, 0 ≤ a → a ≤ b → b ≤ θ → armF θ K b - armF θ K a =
      ∫ x in a..b, (1 + armG θ K x + cos θ * armF θ K x - rhoAl θ K x) / sin θ := by
    intro a b ha hab hb
    rw [hFeq b ⟨by linarith, hb⟩, hFeq a ⟨ha, by linarith⟩]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hFi 0 b le_rfl (by linarith) hb) (hFi 0 a le_rfl ha (by linarith))]
  have hGdiff : ∀ a b, 0 ≤ a → a ≤ b → b ≤ θ → armG θ K b - armG θ K a =
      ∫ x in a..b, (-1 - armF θ K x - cos θ * armG θ K x + rhoBe K x) / sin θ := by
    intro a b ha hab hb
    rw [hGeq b ⟨by linarith, hb⟩, hGeq a ⟨ha, by linarith⟩]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hGi 0 b le_rfl (by linarith) hb) (hGi 0 a le_rfl ha (by linarith))]
  have hρF := hZ.2.2.2.2.1
  have hρG := hZ.2.2.2.2.2
  constructor
  · -- `φ_F ≤ t*`
    by_contra hlt
    push Not at hlt
    have hineq : ∀ t0 t1, 0 ≤ t0 → t0 ≤ t1 → t1 ≤ tStarI θ →
        (fun t => -armF θ K t) t1 - (fun t => -armF θ K t) t0 ≤
          -∫ x in t0..t1, (1 + |cos θ| * (fun t => -armF θ K t) x) / sin θ := by
      intro t0 t1 h0 h01 h1
      have hd := hFdiff t0 t1 h0 h01 (by linarith)
      have hsub : Icc t0 t1 ⊆ Icc 0 θ := Icc_subset_Icc h0 (by linarith)
      have hint2 : IntervalIntegrable (fun x => (1 + |cos θ| * -armF θ K x) / sin θ) volume t0 t1 :=
        ((continuousOn_const.add (continuousOn_const.mul (hFc.mono hsub).neg)).div_const _
          ).intervalIntegrable_of_Icc h01
      have hmono : (∫ x in t0..t1, (1 + |cos θ| * -armF θ K x) / sin θ) ≤
          ∫ x in t0..t1, (1 + armG θ K x + cos θ * armF θ K x - rhoAl θ K x) / sin θ := by
        refine intervalIntegral.integral_mono_ae_restrict h01 hint2 (hFi t0 t1 h0 h01 (by linarith)) ?_
        refine (ae_restrict_iff' measurableSet_Icc).2 (hρF.mono fun x hx hxI => ?_)
        have hxF : x < φF := by linarith [hxI.2]
        have hρ0 := hx ⟨by linarith [hxI.1], hxF⟩
        have hFx := hZ.armF_neg (by linarith [hxI.1]) hxF
        have hGx : 0 ≤ armG θ K x := by
          by_contra h
          exact hK.p0 x (hsub hxI) ⟨hFx, lt_of_not_ge h⟩
        show (1 + |cos θ| * -armF θ K x) / sin θ ≤
          (1 + armG θ K x + cos θ * armF θ K x - rhoAl θ K x) / sin θ
        apply div_le_div_of_nonneg_right _ hs.le
        rw [hρ0, abs_of_neg hc]; nlinarith
      simp only
      linarith
    have hlt' := lt_tStar_of_descent (w := fun t => -armF θ K t) (T := tStarI θ) hs hu hsu
      ((hFc.mono (Icc_subset_Icc_right hTθ)).neg)
      (by show -armF θ K 0 ≤ |cos θ| / sin θ ^ 2; rw [hF0, abs_of_neg hc, neg_div])
      hineq
      (fun t ht => by
        have := hZ.armF_neg ht.1 (by linarith [ht.2])
        show 0 < -armF θ K t; linarith)
    rw [htS] at hlt'; exact lt_irrefl _ hlt'
  · -- `θ − χ_G ≤ t*`
    by_contra hlt
    push Not at hlt
    have hmaps : MapsTo (fun τ => θ - τ) (Icc 0 (tStarI θ)) (Icc 0 θ) :=
      fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hwc : ContinuousOn (fun τ => -armG θ K (θ - τ)) (Icc 0 (tStarI θ)) :=
      (hGc.comp (continuousOn_const.sub continuousOn_id) hmaps).neg
    have hineq : ∀ t0 t1, 0 ≤ t0 → t0 ≤ t1 → t1 ≤ tStarI θ →
        (fun τ => -armG θ K (θ - τ)) t1 - (fun τ => -armG θ K (θ - τ)) t0 ≤
          -∫ x in t0..t1, (1 + |cos θ| * (fun τ => -armG θ K (θ - τ)) x) / sin θ := by
      intro t0 t1 h0 h01 h1
      have hd := hGdiff (θ - t1) (θ - t0) (by linarith) (by linarith) (by linarith)
      have hsub : Icc (θ - t1) (θ - t0) ⊆ Icc 0 θ := Icc_subset_Icc (by linarith) (by linarith)
      have hsubst : (∫ x in t0..t1, (1 + |cos θ| * -armG θ K (θ - x)) / sin θ) =
          ∫ x in (θ - t1)..(θ - t0), (1 + |cos θ| * -armG θ K x) / sin θ :=
        intervalIntegral.integral_comp_sub_left (fun x => (1 + |cos θ| * -armG θ K x) / sin θ) θ
      have hint2 : IntervalIntegrable (fun x => -((1 + |cos θ| * -armG θ K x) / sin θ)) volume
          (θ - t1) (θ - t0) :=
        ((continuousOn_const.add (continuousOn_const.mul (hGc.mono hsub).neg)).div_const _
          ).neg.intervalIntegrable_of_Icc (by linarith)
      have hmono : (∫ x in (θ - t1)..(θ - t0),
            (-1 - armF θ K x - cos θ * armG θ K x + rhoBe K x) / sin θ) ≤
          ∫ x in (θ - t1)..(θ - t0), -((1 + |cos θ| * -armG θ K x) / sin θ) := by
        refine intervalIntegral.integral_mono_ae_restrict (by linarith)
          (hGi _ _ (by linarith) (by linarith) (by linarith)) hint2 ?_
        refine (ae_restrict_iff' measurableSet_Icc).2 (hρG.mono fun x hx hxI => ?_)
        have hxG : χG < x := by linarith [hxI.1]
        have hρ0 := hx ⟨hxG, by linarith [hxI.2]⟩
        have hGx := hZ.armG_neg (by linarith [hxI.2]) hxG
        have hFx : 0 ≤ armF θ K x := by
          by_contra h
          exact hK.p0 x (hsub hxI) ⟨lt_of_not_ge h, hGx⟩
        show (-1 - armF θ K x - cos θ * armG θ K x + rhoBe K x) / sin θ ≤
          -((1 + |cos θ| * -armG θ K x) / sin θ)
        rw [← neg_div]
        apply div_le_div_of_nonneg_right _ hs.le
        rw [hρ0, abs_of_neg hc]; nlinarith
      rw [intervalIntegral.integral_neg] at hmono
      show -armG θ K (θ - t1) - -armG θ K (θ - t0) ≤
        -∫ x in t0..t1, (1 + |cos θ| * -armG θ K (θ - x)) / sin θ
      rw [hsubst]
      linarith
    have hlt' := lt_tStar_of_descent (w := fun τ => -armG θ K (θ - τ)) (T := tStarI θ) hs hu
      hsu hwc (by
        show -armG θ K (θ - 0) ≤ |cos θ| / sin θ ^ 2
        rw [sub_zero, hGθ, abs_of_neg hc, neg_div])
      hineq
      (fun τ hτ => by
        have := hZ.armG_neg (x := θ - τ) (by linarith [hτ.1]) (by linarith [hτ.2])
        show 0 < -armG θ K (θ - τ); linarith)
    rw [htS] at hlt'; exact lt_irrefl _ hlt'

end AngledSofa.Obtuse.PatternI
