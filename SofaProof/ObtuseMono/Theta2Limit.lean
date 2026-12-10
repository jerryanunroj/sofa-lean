import SofaProof.ObtuseMono.Theta1Cont
import SofaProof.ObtuseFive.RootEqs
import SofaProof.ObtuseFive.LamBound
import SofaProof.ObtuseFive.Assembly

/-!
# The left limit of the five-phase area at `θ₂`

The proof of Theorem 13.6.5(a) (Section 16.5.2) says: "At θ₂ the last five-phase sofa is the
first three-phase sofa", and "The area is continuous at θ₁ and θ₂ by the matching of the phase
data."  The matching of the phase data at `θ₂` is Theorem 13.6.3(a),(d): the branch
`θ ↦ (φ, ψ, λ)(θ)` is continuous on `[π/2, θ₂]`, and it ends at `L = 0`, `ψ = θ₂ - φ`, with
`(λ, φ) = (lam3 θ₂ t₁, t₁)` of the three-phase sofa `G_{θ₂}`.  This is the named input
`ObtuseBranchEndθ₂`.  From it we prove `ObtuseFiveAreaLeftLimitθ₂`:

* at the end point the obtuse-type arm is the three-phase arm
  (`obtuseTypeArm_eq_threePhaseArm`, `TestsObtuse.lean`);
* the pieces of the obtuse-type arm (`fI`, the middle phase `armMiddle`, `gI`) are jointly
  continuous in the parameters (`continuousAt_armMiddle` for the middle phase, on the strip
  `π/2 < θ < 2π/3`, where `κ₃² < 0`); the two other pieces (`fMid` on `[φ, θ - ψ]` and `gII` on
  `[ψ, θ - φ]`) live on intervals that shrink to the points `t₁` and `θ₂ - t₁`;
* the family "five-phase arm for `θ < θ₂`, three-phase arm of `θ₂` for `θ ≥ θ₂`" is an
  `ArmFamily` at `θ₂` (`VolCont.lean`), and the frontier of `G_{θ₂}` is null
  (`FrontierNull.lean`).

The compactness argument of `ObtuseFive/LateObtuseRed.lean` (with `lamBoundsWeak`) reduces
`ObtuseBranchEndθ₂` to the statement `ObtuseBranchClusterθ₂` that every limit point of the
branch constants is `endX` (`obtuseBranchEnd_of_cluster`).  Compactness does not identify the
limit point: a limit point satisfies the relaxed obtuse equations at `θ₂` (`JOf`, `MIOf`, `MROf`),
but at `L = 0` the two moment equations degenerate, and Theorem 13.6.3(d) identifies the end
point through the regularized system `(J_O, R, I / L²)`.  So the identification stays a named
input.
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa

/-! ## Joint continuity of the middle phase -/

/-- **The middle phase is jointly continuous** in `(θ, h, P₂, ξ)` on the strip
`π/2 < θ < 2π/3`, where `C₀(h) ≠ 0`. -/
theorem continuousAt_armMiddle {q₀ : ℝ × ℝ × ℝ × ℝ} (hθ : q₀.1 ∈ Ioo (π / 2) (2 * π / 3))
    (hC : C₀ q₀.1 q₀.2.1 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => armMiddle q.1 q.2.1 q.2.2.1 q.2.2.2) q₀ := by
  set Y := {q : ℝ × ℝ × ℝ × ℝ | q.1 ∈ Ioo (π / 2) (2 * π / 3)} with hYdef
  have hY : IsOpen Y := isOpen_Ioo.preimage continuous_fst
  have lift : ∀ {G : ℝ × ℝ × ℝ × ℝ → ℝ}, Continuous (fun q : Y => G q) → ContinuousAt G q₀ :=
    fun h => (continuousOn_iff_continuous_domRestrict.mpr h).continuousAt (hY.mem_nhds hθ)
  have hθY : Continuous fun q : Y => (q : ℝ × ℝ × ℝ × ℝ).1 := by fun_prop
  have hθs : ∀ q : Y, (q : ℝ × ℝ × ℝ × ℝ).1 ∈ ObtuseFive.AngStrip := fun q => ⟨q.2.1.le, q.2.2⟩
  have cC0h : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => C₀ q.1 q.2.1) q₀ :=
    lift (ObtuseFive.cont_C₀' hθY hθs (ξ := fun q : Y => (q : ℝ × ℝ × ℝ × ℝ).2.1) (by fun_prop))
  have cS1 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => S₁ q.1 q.2.2.2) q₀ :=
    lift (ObtuseFive.cont_S₁' hθY hθs (ξ := fun q : Y => (q : ℝ × ℝ × ℝ × ℝ).2.2.2)
      (by fun_prop))
  have hS1j : Continuous (Function.uncurry fun (q : Y) (x : ℝ) => S₁ (q : ℝ × ℝ × ℝ × ℝ).1 x) :=
    ObtuseFive.cont_S₁' (θ := fun z : Y × ℝ => (z.1 : ℝ × ℝ × ℝ × ℝ).1) (by fun_prop)
      (fun z => hθs z.1) (ξ := fun z : Y × ℝ => z.2) continuous_snd
  have cC2h : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => C₂ q.1 q.2.1) q₀ :=
    lift (continuous_integral_param hS1j continuous_const (by fun_prop))
  have cC2ξ : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => C₂ q.1 q.2.2.2) q₀ :=
    lift (continuous_integral_param hS1j continuous_const (by fun_prop))
  have hs0 : sin q₀.1 ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) (by linarith [pi_pos, hθ.2])).ne'
  have hc0 : cos q₀.1 - 1 / 2 ≠ 0 := by
    have := cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [pi_pos, hθ.2])
    linarith
  have cfst : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.1) q₀ := continuousAt_fst
  have csin : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => sin q.1) q₀ :=
    continuous_sin.continuousAt.comp cfst
  have ccos : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => cos q.1) q₀ :=
    continuous_cos.continuousAt.comp cfst
  have ck : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => kappa3Sq q.1) q₀ := by
    unfold kappa3Sq
    exact ((continuousAt_const.mul (ccos.pow 2)).sub continuousAt_const).div
      (continuousAt_const.mul (csin.pow 2)) (by positivity)
  have cK : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => K₀ q.1) q₀ := by
    unfold K₀
    exact ((ccos.mul (continuousAt_const.sub ccos)).mul (continuousAt_const.sub ccos)).div
      (continuousAt_const.mul (csin.pow 3)) (by positivity)
  have cP : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1) q₀ := by fun_prop
  have cD : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => (kappa3Sq q.1 * q.2.2.1 + K₀ q.1) / C₀ q.1 q.2.1)
      q₀ := ((ck.mul cP).add cK).div cC0h hC
  show ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
    (q.2.2.1 - K₀ q.1 * C₂ q.1 q.2.1) / C₀ q.1 q.2.1 +
      (kappa3Sq q.1 * q.2.2.1 + K₀ q.1) / C₀ q.1 q.2.1 * C₂ q.1 q.2.2.2 +
      sin q.1 * ((kappa3Sq q.1 * q.2.2.1 + K₀ q.1) / C₀ q.1 q.2.1) / (cos q.1 - 1 / 2) *
        S₁ q.1 q.2.2.2) q₀
  exact (((cP.sub (cK.mul cC2h)).div cC0h hC).add (cD.mul cC2ξ)).add
    (((csin.mul cD).div (ccos.sub continuousAt_const) hc0).mul cS1)

/-! ## The three-phase sofa at `θ₂` -/

/-- The switching angle of the three-phase sofa `G_{θ₂}`. -/
def t₂ : ℝ := threePhaseAngle θ₂

/-- The end point of the five-phase branch at `θ₂`: `(φ, ψ, λ) = (t₁, θ₂ - t₁, lam3 θ₂ t₁)`. -/
def endX : ℝ × ℝ × ℝ := (t₂, θ₂ - t₂, lam3 θ₂ t₂)

/-- **Theorem 13.6.3(a),(d)** (the five-phase family is continuous on `[π/2, θ₂]`, and "At θ₂
... The branch ends at L = 0, ψ = θ₂ - φ, with (λ, φ) = (λ, t₁) of the three-phase sofa
G_{θ₂}"): the branch constants tend to `endX` as `θ ↑ θ₂` (open obligation). -/
def ObtuseBranchEndθ₂ : Prop := Tendsto obtuseFivePhaseConstants (𝓝[<] θ₂) (𝓝 endX)

/-- **Theorem 13.6.3(d), as a statement on limit points** ("The branch ends at L = 0,
ψ = θ₂ - φ, with (λ, φ) = (λ, t₁) of the three-phase sofa G_{θ₂}. This is the unique zero at
L = 0 ... of the analytically extended system (J_O, R, I/L²)"): every limit point of the branch
constants as `θ ↑ θ₂` is the three-phase datum `endX` (open obligation). -/
def ObtuseBranchClusterθ₂ : Prop :=
  ∀ a : ℝ × ℝ × ℝ, MapClusterPt a (𝓝[<] θ₂) obtuseFivePhaseConstants → a = endX

/-- **The end point of the branch from its limit points**, by compactness: the branch constants
stay in a compact box (`ObtuseFive.obtuseTriple_bounds`, `ObtuseFive.lamBoundsWeak`), so a
unique limit point is a limit. -/
theorem obtuseBranchEnd_of_cluster (po : ObtuseParameters) (h : ObtuseBranchClusterθ₂) :
    ObtuseBranchEndθ₂ := by
  have hK : IsCompact (Icc (0 : ℝ) π ×ˢ (Icc (0 : ℝ) π ×ˢ Icc (-2 : ℝ) 3000)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ fun a _ ha => h a ha
  filter_upwards [Ioo_mem_nhdsLT (pi_div_two_lt_θ₂ po)] with θ hθ
  have hT := obtuseTriple_branch po hθ
  obtain ⟨b1, b2, b3, b4⟩ := ObtuseFive.obtuseTriple_bounds hT
  obtain ⟨l1, l2⟩ := ObtuseFive.lamBoundsWeak θ (Ioo_subset_Ico_self hθ) _ hT
  have hπ := θ₂_lt_pi po
  exact ⟨⟨b1.le, by linarith [hθ.2]⟩, ⟨b3.le, by linarith [hθ.2]⟩, ⟨l1, l2⟩⟩

/-- The three-phase arm of `G_{θ₂}`. -/
def armT : ℝ → ℝ := threePhaseArm θ₂ t₂

/-- The five-phase arms below `θ₂`, extended by the three-phase arm of `θ₂`. -/
def armE (θ : ℝ) : ℝ → ℝ := if θ < θ₂ then armO θ else armT

section Theta2

variable (po : ObtuseParameters)
include po

theorem θ₂_pos : 0 < θ₂ := lt_trans (by positivity) (pi_div_two_lt_θ₂ po)

theorem spec_t₂ : ThreePhaseSpec θ₂ t₂ := by
  obtain ⟨-, t, ht, -⟩ := theta2Spec_θ₂ po
  exact Classical.epsilon_spec ⟨t, ht⟩

theorem continuous_armT : Continuous armT :=
  ThreePhaseSpec.continuous_arm (pi_div_two_lt_θ₂ po).le (θ₂_lt_pi po) (spec_t₂ po)

theorem armT_eq (t : ℝ) : armT t = obtuseTypeArm θ₂ endX.1 endX.2.1 endX.2.2 t := by
  have hs : sin θ₂ ≠ 0 := (sin_pos_of_pos_of_lt_pi (θ₂_pos po) (θ₂_lt_pi po)).ne'
  have h := spec_t₂ po
  have ht : sin t₂ ≠ 0 := (sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2.1, θ₂_lt_pi po, pi_pos])).ne'
  exact (obtuseTypeArm_eq_threePhaseArm hs ht t).symm

omit po in
theorem Gobtuse_θ₂ : Gobtuse θ₂ = sofaOfArm θ₂ (armE θ₂) := by
  simp only [Gobtuse, lt_irrefl, if_false, armE, threePhaseSofa, armT, t₂]

omit po in
theorem armE_of_lt {θ : ℝ} (h : θ < θ₂) : armE θ = armO θ := if_pos h

omit po in
theorem armE_of_ge {θ : ℝ} (h : θ₂ ≤ θ) : armE θ = armT := if_neg (not_lt.mpr h)

/-- The parameter point of `(θ, t)` below `θ₂`. -/
def Qp (z : ℝ × ℝ) : AcuteMono.Par × ℝ := ((z.1, obtuseFivePhaseConstants z.1), z.2)

/-- **Joint continuity of the extended arm at `(θ₂, u)`**, for `u` off the two breakpoints. -/
theorem continuousAt_armE (hL : ObtuseBranchEndθ₂) {u : ℝ} (n1 : u ≠ t₂) (n2 : u ≠ θ₂ - t₂) :
    ContinuousAt (fun z : ℝ × ℝ => armE z.1 z.2) (θ₂, u) := by
  have h3 := spec_t₂ po
  have hπ := θ₂_lt_pi po
  set s : Set (ℝ × ℝ) := {z | z.1 < θ₂} with hs
  set s' : Set (ℝ × ℝ) := {z | θ₂ ≤ z.1} with hs'
  set Q₀ : AcuteMono.Par × ℝ := ((θ₂, endX), u) with hQ₀
  have hQ₀O : Q₀ ∈ AcuteMono.Opn := ⟨θ₂_pos po, hπ⟩
  -- the parameter point tends to `Q₀` from the left
  have hfst : Tendsto (fun z : ℝ × ℝ => z.1) (𝓝[s] (θ₂, u)) (𝓝[<] θ₂) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => hz⟩
  have hQ : Tendsto Qp (𝓝[s] (θ₂, u)) (𝓝 Q₀) := by
    refine ((hfst.mono_right nhdsWithin_le_nhds).prodMk_nhds (hL.comp hfst)).prodMk_nhds ?_
    exact (continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds
  have hev : ∀ {P : AcuteMono.Par × ℝ → Prop}, IsOpen {p | P p} → P Q₀ →
      ∀ᶠ z in 𝓝[s] (θ₂, u), P (Qp z) := fun ho h => hQ.eventually (ho.mem_nhds h)
  -- below `θ₂` the arm is of obtuse type
  have hobt : ∀ᶠ z in 𝓝[s] (θ₂, u), θ₁ < z.1 ∧ z.1 < θ₂ := by
    have h1 : ∀ᶠ z in 𝓝 ((θ₂, u) : ℝ × ℝ), θ₁ < z.1 :=
      (continuous_fst.tendsto _).eventually (lt_mem_nhds po.order.2.1)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z a b
    exact ⟨a, b⟩
  have harmO : ∀ {z : ℝ × ℝ}, θ₁ < z.1 → z.1 < θ₂ →
      armE z.1 z.2 = obtuseTypeArm z.1 (obtuseFivePhaseConstants z.1).1
        (obtuseFivePhaseConstants z.1).2.1 (obtuseFivePhaseConstants z.1).2.2 z.2 := by
    intro z a b
    rw [armE_of_lt b, armO, obtuseFivePhaseArm, if_neg (not_lt.mpr (po.after z.1 ⟨a, b⟩).le)]
  have hval : armE θ₂ u = armT u := by rw [armE_of_ge le_rfl]
  -- the left limit along a piece
  have hpiece : ∀ {G : AcuteMono.Par × ℝ → ℝ}, ContinuousAt G Q₀ → G Q₀ = armT u →
      (∀ᶠ z in 𝓝[s] (θ₂, u), armE z.1 z.2 = G (Qp z)) →
      Tendsto (fun z : ℝ × ℝ => armE z.1 z.2) (𝓝[s] (θ₂, u)) (𝓝 (armT u)) := by
    intro G hG hG0 he
    rw [← hG0]
    exact (hG.tendsto.comp hQ).congr' (he.mono fun z h => h.symm)
  have hleft : Tendsto (fun z : ℝ × ℝ => armE z.1 z.2) (𝓝[s] (θ₂, u)) (𝓝 (armT u)) := by
    rcases lt_or_gt_of_ne n1 with r1 | r1
    · refine hpiece (G := fun p => fI p.1.1 p.1.2.2.2 p.2)
        (AcuteMono.continuousOn_fI_O.continuousAt (AcuteMono.isOpen_Opn.mem_nhds hQ₀O)) ?_ ?_
      · rw [armT_eq po]
        show fI θ₂ endX.2.2 u = obtuseTypeArm θ₂ endX.1 endX.2.1 endX.2.2 u
        rw [obtuseTypeArm, if_pos (show u ≤ endX.1 from r1.le)]
      · filter_upwards [hobt, hev (P := fun p => p.2 < p.1.2.1)
          (isOpen_lt (by fun_prop) (by fun_prop)) r1] with z ⟨a, b⟩ c
        rw [harmO a b]
        simp only [Qp] at c
        simp only [obtuseTypeArm, if_pos c.le, Qp]
    rcases lt_or_gt_of_ne n2 with r2 | r2
    · -- the middle phase
      have hC : C₀ θ₂ (θ₂ - t₂ - θ₂ / 2) ≠ 0 :=
        (C₀_pos hπ (by rw [abs_le]; constructor <;> linarith [h3.1, h3.2.1])).ne'
      have hM : ContinuousAt (fun p : AcuteMono.Par × ℝ =>
          armMiddle p.1.1 (p.1.2.2.1 - p.1.1 / 2)
            ((fMid p.1.1 p.1.2.1 p.1.2.2.2 (p.1.1 - p.1.2.2.1) +
              gII p.1.1 p.1.2.1 p.1.2.2.2 (p.1.1 - p.1.2.2.1)) / 2) (p.2 - p.1.1 / 2)) Q₀ := by
        have c1 : ContinuousAt (fun p : AcuteMono.Par × ℝ =>
            fMid p.1.1 p.1.2.1 p.1.2.2.2 (p.1.1 - p.1.2.2.1)) Q₀ := by
          have hm : ((Q₀.1, Q₀.1.1 - Q₀.1.2.2.1) : AcuteMono.Par × ℝ) ∈ AcuteMono.Opn :=
            hQ₀O
          exact ContinuousAt.comp (g := fun p : AcuteMono.Par × ℝ => fMid p.1.1 p.1.2.1 p.1.2.2.2 p.2)
            (f := fun p : AcuteMono.Par × ℝ => ((p.1, p.1.1 - p.1.2.2.1) : AcuteMono.Par × ℝ))
            (AcuteMono.continuousOn_fMid_O.continuousAt (AcuteMono.isOpen_Opn.mem_nhds hm))
            (by fun_prop)
        have c2 : ContinuousAt (fun p : AcuteMono.Par × ℝ =>
            gII p.1.1 p.1.2.1 p.1.2.2.2 (p.1.1 - p.1.2.2.1)) Q₀ := by
          have hm : ((Q₀.1, Q₀.1.2.2.1) : AcuteMono.Par × ℝ) ∈ AcuteMono.Opn := hQ₀O
          exact ContinuousAt.comp
            (g := fun p : AcuteMono.Par × ℝ => gII p.1.1 p.1.2.1 p.1.2.2.2 (p.1.1 - p.2))
            (f := fun p : AcuteMono.Par × ℝ => ((p.1, p.1.2.2.1) : AcuteMono.Par × ℝ))
            (continuousOn_gII_O.continuousAt (AcuteMono.isOpen_Opn.mem_nhds hm)) (by fun_prop)
        have hι : ContinuousAt (fun p : AcuteMono.Par × ℝ =>
            ((p.1.1, p.1.2.2.1 - p.1.1 / 2,
              (fMid p.1.1 p.1.2.1 p.1.2.2.2 (p.1.1 - p.1.2.2.1) +
                gII p.1.1 p.1.2.1 p.1.2.2.2 (p.1.1 - p.1.2.2.1)) / 2, p.2 - p.1.1 / 2) :
              ℝ × ℝ × ℝ × ℝ)) Q₀ := by
          refine continuousAt_fst.fst.prodMk (ContinuousAt.prodMk (by fun_prop)
            (ContinuousAt.prodMk ((c1.add c2).div_const 2) (by fun_prop)))
        refine ContinuousAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ =>
          armMiddle q.1 q.2.1 q.2.2.1 q.2.2.2) ?_ hι
        refine continuousAt_armMiddle ⟨pi_div_two_lt_θ₂ po, ObtuseFive.θ₂_lt_two_pi_div_three⟩ ?_
        exact hC
      refine hpiece hM ?_ ?_
      · rw [armT_eq po]
        show armMiddle θ₂ (endX.2.1 - θ₂ / 2) ((fMid θ₂ endX.1 endX.2.2 (θ₂ - endX.2.1) +
          gII θ₂ endX.1 endX.2.2 (θ₂ - endX.2.1)) / 2) (u - θ₂ / 2) =
            obtuseTypeArm θ₂ endX.1 endX.2.1 endX.2.2 u
        rw [obtuseTypeArm, if_neg (show ¬ u ≤ endX.1 from not_le.mpr r1),
          if_neg (show ¬ u ≤ θ₂ - endX.2.1 from not_le.mpr (show θ₂ - (θ₂ - t₂) < u by linarith)),
          if_pos (show u ≤ endX.2.1 from r2.le)]
      · filter_upwards [hobt, hev (P := fun p => p.1.2.1 < p.2)
          (isOpen_lt (by fun_prop) (by fun_prop)) r1,
          hev (P := fun p => p.1.1 - p.1.2.2.1 < p.2) (isOpen_lt (by fun_prop) (by fun_prop))
            (show θ₂ - (θ₂ - t₂) < u by linarith),
          hev (P := fun p => p.2 < p.1.2.2.1) (isOpen_lt (by fun_prop) (by fun_prop)) r2]
          with z ⟨a, b⟩ c d e
        rw [harmO a b]
        simp only [Qp] at c d e
        simp only [obtuseTypeArm, if_neg (not_le.mpr c), if_neg (not_le.mpr d), if_pos e.le, Qp]
    · -- phase V
      refine hpiece (G := fun p => gI p.1.1 p.1.2.2.2 (p.1.1 - p.2))
        (AcuteMono.continuousOn_gI_O.continuousAt (AcuteMono.isOpen_Opn.mem_nhds hQ₀O)) ?_ ?_
      · rw [armT_eq po]
        show gI θ₂ endX.2.2 (θ₂ - u) = obtuseTypeArm θ₂ endX.1 endX.2.1 endX.2.2 u
        rw [obtuseTypeArm, if_neg (show ¬ u ≤ endX.1 from not_le.mpr (show t₂ < u by linarith)),
          if_neg (show ¬ u ≤ θ₂ - endX.2.1 from not_le.mpr (show θ₂ - (θ₂ - t₂) < u by linarith)),
          if_neg (show ¬ u ≤ endX.2.1 from not_le.mpr r2),
          if_neg (show ¬ u ≤ θ₂ - endX.1 from not_le.mpr r2)]
      · filter_upwards [hobt, hev (P := fun p => p.1.2.1 < p.2)
          (isOpen_lt (by fun_prop) (by fun_prop)) (show t₂ < u by linarith),
          hev (P := fun p => p.1.1 - p.1.2.2.1 < p.2) (isOpen_lt (by fun_prop) (by fun_prop))
            (show θ₂ - (θ₂ - t₂) < u by linarith),
          hev (P := fun p => p.1.2.2.1 < p.2) (isOpen_lt (by fun_prop) (by fun_prop)) r2,
          hev (P := fun p => p.1.1 - p.1.2.1 < p.2) (isOpen_lt (by fun_prop) (by fun_prop)) r2]
          with z ⟨a, b⟩ c d e g
        rw [harmO a b]
        simp only [Qp] at c d e g
        simp only [obtuseTypeArm, if_neg (not_le.mpr c), if_neg (not_le.mpr d),
          if_neg (not_le.mpr e), if_neg (not_le.mpr g), Qp]
  have hright : Tendsto (fun z : ℝ × ℝ => armE z.1 z.2) (𝓝[s'] (θ₂, u)) (𝓝 (armT u)) := by
    have hc : Tendsto (fun z : ℝ × ℝ => armT z.2) (𝓝[s'] (θ₂, u)) (𝓝 (armT u)) :=
      (((continuous_armT po).comp continuous_snd).tendsto (θ₂, u)).mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [armE_of_ge hz]
  have hU : s ∪ s' = univ := by
    ext z; simp only [hs, hs', mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact lt_or_ge _ _
  rw [ContinuousAt, hval, ← nhdsWithin_univ, ← hU, nhdsWithin_union]
  exact hleft.sup hright

/-- **The extended arms are bounded uniformly near `θ₂`.** -/
theorem ev_bound_armE (hfv : FiveValidity) (hL : ObtuseBranchEndθ₂) :
    ∃ C, ∀ᶠ θ in 𝓝 θ₂, ∀ x, |x| ≤ 10 → |armE θ x| ≤ C := by
  have hs2 : 0 < sin θ₂ := sin_pos_of_pos_of_lt_pi (θ₂_pos po) (θ₂_lt_pi po)
  set σ := sin θ₂ / 2 with hσdef
  have hσ : 0 < σ := by rw [hσdef]; linarith
  have hsin : ∀ᶠ θ in 𝓝 θ₂, σ < sin θ :=
    continuous_sin.continuousAt.eventually (lt_mem_nhds (by rw [hσdef]; linarith))
  have hl : ∀ᶠ θ in 𝓝[<] θ₂, |(obtuseFivePhaseConstants θ).2.2| < |endX.2.2| + 1 :=
    ((continuous_abs.tendsto _).comp ((continuous_snd.tendsto _).comp
      ((continuous_snd.tendsto _).comp hL))).eventually (gt_mem_nhds (by linarith))
  have hl' := eventually_nhdsWithin_iff.mp hl
  have hpi : ∀ᶠ θ in 𝓝 θ₂, π / 2 < θ := lt_mem_nhds (pi_div_two_lt_θ₂ po)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-10 : ℝ) 10) (continuous_armT po).continuousOn
  refine ⟨max M (1 / 2 + 1 / σ + (|endX.2.2| + 1)), ?_⟩
  filter_upwards [hsin, hl', hpi] with θ hs hlam hp x hx
  rcases lt_or_ge θ θ₂ with h | h
  · rw [armE_of_lt h]
    have hθ : θ ∈ Ioo (π / 2) θ₂ := ⟨hp, h⟩
    have hsp : 0 < sin θ := hσ.trans hs
    have hT := obtuseTriple_branch po hθ
    have := abs_arm_le hsp hT (hfv θ hθ _ hT).P1 x
    have h1 : 1 / sin θ ≤ 1 / σ := one_div_le_one_div_of_le hσ hs.le
    have := hlam h
    unfold armO
    exact le_max_of_le_right (by linarith)
  · rw [armE_of_ge h]
    have := hM x (abs_le.mp hx)
    rw [Real.norm_eq_abs] at this
    exact le_max_of_le_left this

/-- The extended arms near `θ₂` form an `ArmFamily`. -/
theorem armFamily_θ₂ (hfv : FiveValidity) (hL : ObtuseBranchEndθ₂) : ArmFamily θ₂ id armE where
  hΘ := continuousAt_id
  h0 := θ₂_pos po
  hπ := θ₂_lt_pi po
  hF := by
    filter_upwards [lt_mem_nhds (pi_div_two_lt_θ₂ po)] with θ hp
    rcases lt_or_ge θ θ₂ with h | h
    · rw [armE_of_lt h]; exact (oSetup_branch po hfv ⟨hp, h⟩).hf
    · rw [armE_of_ge h]; exact continuous_armT po
  hB := ev_bound_armE po hfv hL
  hC := by
    have hnull : volume ({t₂, θ₂ - t₂} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    exact continuousAt_armE po hL hu.1 hu.2

end Theta2

/-- **The left limit of the five-phase area at `θ₂`** (proof of Theorem 13.6.5(a),
Section 16.5.2), from the validity conditions and the end point of the branch
(Theorem 13.6.3(a),(d)). -/
theorem obtuseFiveAreaLeftLimitθ₂ (po : ObtuseParameters) (hfv : FiveValidity)
    (hL : ObtuseBranchEndθ₂) : ObtuseFiveAreaLeftLimitθ₂ := by
  have A := armFamily_θ₂ po hfv hL
  have hN : volume (frontier (sofaOfArm (id θ₂) (armE θ₂))) = 0 := by
    show volume (frontier (sofaOfArm θ₂ (armE θ₂))) = 0
    rw [armE_of_ge le_rfl]
    exact volume_frontier_sofaOfArm (θ₂_pos po) (θ₂_lt_pi po) (continuous_armT po)
  have h : Tendsto (fun θ => volume (sofaOfArm θ (armE θ))) (𝓝 θ₂)
      (𝓝 (volume (sofaOfArm θ₂ (armE θ₂)))) := A.tendsto_volume hN
  rw [← Gobtuse_θ₂] at h
  have h2 : Tendsto (fun θ => volume (Gobtuse θ)) (𝓝[<] θ₂) (𝓝 (volume (Gobtuse θ₂))) := by
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    rw [armE_of_lt hθ, Gobtuse_eq_armO hθ]
  have hne := volume_Gobtuse_ne_top po ⟨pi_div_two_lt_θ₂ po, le_rfl⟩
  exact (ENNReal.tendsto_toReal hne).comp h2

/-- The same, with the end point of the branch reduced by compactness to its limit points. -/
theorem obtuseFiveAreaLeftLimitθ₂_of_cluster (po : ObtuseParameters) (hfv : FiveValidity)
    (hc : ObtuseBranchClusterθ₂) : ObtuseFiveAreaLeftLimitθ₂ :=
  obtuseFiveAreaLeftLimitθ₂ po hfv (obtuseBranchEnd_of_cluster po hc)

end AngledSofa.ObtuseMono
