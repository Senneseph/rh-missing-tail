import Mathlib
import RhAttack.OnlineZetaDiskGeom
import RhAttack.OnlineZetaJ1Band
import RhAttack.OnlineZetaJ1GapBase
import RhAttack.OnlineZetaJ1GapImGe2
import RhAttack.OnlineZetaJ1RelSegL
import RhAttack.OnlineZetaJ1RelSegR
import RhAttack.OnlineZetaJ1Engine
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaArcMain

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 3200000

open Real Complex OnlineZetaDiskGeom OnlineZetaJ1Band

noncomputable section
namespace OnlineZetaJ1BandNonzero

lemma T02_eq : T02 = (707:ℝ)/100 := by norm_num [T02, T0]

/-! ## 1. band geometry side-lemmas -/

lemma tauOut_le_T02_add_R {σ : ℝ} : tauOut σ ≤ T02 + R := by
  dsimp only [tauOut]
  have h1 : Real.sqrt (R ^ 2 - (σ - 1 / 2) ^ 2) ≤ Real.sqrt (R ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (σ - 1 / 2)])
  have h2 : Real.sqrt (R ^ 2) = R := Real.sqrt_sq (le_of_lt R_pos)
  linarith

lemma tauIn_ge_1407_100 {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    (1407:ℝ)/100 ≤ tauIn σ := by
  dsimp only [tauIn]
  have hq0 : (0:ℝ) ≤ (28350633149897731125463880435641374225311887032318056698502781158252639725982039/100000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := by norm_num
  have hq2 : 502349/10000 ≤ (25 * (28350633149897731125463880435641374225311887032318056698502781158252639725982039/100000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ))^2 := by norm_num
  have hsqrt : Real.sqrt (502349/10000) * (1/25) ≤ (28350633149897731125463880435641374225311887032318056698502781158252639725982039/100000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
    OnlineZetaJ1GapBase.qd25_le hq0 hq2
  have h1 : (σ - 1/2)^2 ≤ (1/2:ℝ)^2 := by
    have h2 : σ * (σ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hσ0 (by linarith)
    nlinarith
  have h2 : (7:ℝ)^2 ≤ Rin^2 - (σ - 1/2)^2 := by
    rw [OnlineZetaJ1GapBase.Rin_sq_expand]
    have h3 : (49:ℝ) ≤ 502353/10000 - (28350633149897731125463880435641374225311887032318056698502781158252639725982039/100000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) - 1/4 := by norm_num
    linarith
  have h3 := OnlineZetaArcMain.le_sqrt_of_sq_le h2
  linarith [T02_eq]

lemma t_lo_le_tauIn {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    OnlineZetaJ1Engine.t_lo ≤ tauIn σ := by
  dsimp only [tauIn, OnlineZetaJ1Engine.t_lo]
  have hq0 : (0:ℝ) ≤ (28350633149897731125463880435641374225311887032318056698502781158252639725982039/100000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := by norm_num
  have hq2 : 502349/10000 ≤ (25 * (28350633149897731125463880435641374225311887032318056698502781158252639725982039/100000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ))^2 := by norm_num
  have hsqrt : Real.sqrt (502349/10000) * (1/25) ≤ (28350633149897731125463880435641374225311887032318056698502781158252639725982039/100000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
    OnlineZetaJ1GapBase.qd25_le hq0 hq2
  have h1 : (σ - 1/2)^2 ≤ (1/2:ℝ)^2 := by
    have h2 : σ * (σ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hσ0 (by linarith)
    nlinarith
  have h2 : ((141199499053/10000000000:ℝ) - T02)^2
      ≤ Rin^2 - (σ - 1/2)^2 := by
    rw [OnlineZetaJ1GapBase.Rin_sq_expand]
    have h3 : ((141199499053/10000000000:ℝ) - T02)^2
        ≤ 502353/10000 - (28350633149897731125463880435641374225311887032318056698502781158252639725982039/100000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) - 1/4 := by
      simp only [T02, T0]
      norm_num
    linarith
  have h3 := OnlineZetaArcMain.le_sqrt_of_sq_le h2
  linarith [T02_eq]

lemma T02_add_R_le_t_hi : T02 + R ≤ OnlineZetaJ1Engine.t_hi := by
  have h1 : Real.sqrt (502349/10000) ≤ (70876583/10000000:ℝ) :=
    OnlineZetaArcMain.sqrt_le_of_le_sq (by norm_num) (by norm_num)
  have h2 : R ≤ (70976583/10000000:ℝ) := by
    linarith [OnlineZetaJ1GapBase.R_eq]
  dsimp only [OnlineZetaJ1Engine.t_hi]
  linarith [T02_eq]

/-! ## 2. the denominator is nonzero on the band -/

lemma one_sub_two_cpow_ne_zero_band {s : ℂ}
    (him_lo : (1407:ℝ)/100 ≤ s.im) (him_hi : s.im ≤ (1417:ℝ)/100) :
    1 - (2:ℂ)^(1-s) ≠ 0 := by
  intro h
  have h2 : (2:ℂ)^(1-s) = 1 := (sub_eq_zero.mp h).symm
  have hlog : Complex.log (2:ℂ) = (Real.log 2 : ℂ) := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.ofReal_re]
      congr 1
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ))]
    · rw [Complex.log_im, Complex.ofReal_im]
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0), hlog] at h2
  rw [Complex.exp_eq_one_iff] at h2
  obtain ⟨n, hn⟩ := h2
  have hpi : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
      = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hpi] at hn
  have him3 := congr_arg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
    Complex.sub_re, Complex.one_im, Complex.one_re, Complex.I_re, Complex.I_im] at him3
  ring_nf at him3
  have hneq : s.im * Real.log 2 = -(n:ℝ) * (2 * Real.pi) := by linarith
  have hlo : (9.7:ℝ) < s.im * Real.log 2 := by
    have h1 : (1407/100:ℝ) * Real.log 2 ≤ s.im * Real.log 2 :=
      mul_le_mul_of_nonneg_right him_lo (by linarith [Real.log_two_gt_d9])
    have h2 : (1407/100:ℝ) * (0.6931471803:ℝ) > (9.7:ℝ) := by norm_num
    linarith [Real.log_two_gt_d9]
  have hhi : s.im * Real.log 2 < (9.83:ℝ) := by
    have h1 : s.im * Real.log 2 ≤ (1417/100:ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right him_hi (by linarith [Real.log_two_gt_d9])
    have h2 : (1417/100:ℝ) * (0.6931471808:ℝ) < (9.83:ℝ) := by norm_num
    linarith [Real.log_two_lt_d9]
  have hpi1 : 2 * Real.pi < (6.2832:ℝ) := by linarith [Real.pi_lt_d20]
  have hpi2 : (12.5663:ℝ) < 4 * Real.pi := by linarith [Real.pi_gt_d20]
  by_cases hn0 : 0 ≤ n
  · have hnp : -(n:ℝ) * (2 * Real.pi) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · have hnn : (0:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn0
        linarith
      · linarith [Real.pi_pos]
    linarith
  · have hn1 : n ≤ -1 := by omega
    rcases eq_or_lt_of_le hn1 with hq | hq
    · subst hq
      simp only [Int.cast_neg, Int.cast_one] at hneq
      linarith
    · have hn2 : n ≤ -2 := by omega
      have hge : (4:ℝ) * Real.pi ≤ -(n:ℝ) * (2 * Real.pi) := by
        have h1 : (2:ℝ) ≤ -(n:ℝ) := by
          have hcn : (n:ℝ) ≤ -2 := by exact_mod_cast hn2
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1
          (by linarith [Real.pi_pos] : (0:ℝ) ≤ 2 * Real.pi)
        linarith
      linarith

/-! ## 3. the numeric thresholds -/

lemma elo_dec : (50125/100000000:ℝ) ≤ (91285628142697844613583811433225059667735388882050407016349749098924991398581570485373626127907001910481865631348022827104747358570378272346875014577743902944686801858847010382690811112691042088674422385253542491722663846936999328182326156353576984495267516371845361302667452348249691165147483594486754856746845035603967613510788263187645641060470959491469745924494297807579715573788757998661090632425749767411287252918318415139384865038866774934157089293588059838174105369504124348223209432996860811106192857899451105408565026994521491432985144589457411143106212483403313768626016751336851405415329165926975751741008745497909375012232049199377301929398525593384700440682931406905212559852173531515013352396914931800766109832733595981699660638237815482941767712390739738829085654625157719667000490779753634634806867935397161017046398721962513778627533806201147017162999902723397810119371223380400784715990625891146059280238120644110387705605604340007049035347642647570686210409821602626970024193791254976347596534244913639482368731720008599787235467223580651219777238003913658950090482768196157362192961989457316479626818852597855232871249572748772326405770523601191578401280505717691053570532379214454571746884093128084975609736752999747747561315979385262660823924775863812411438820526406760783110811237179762334736731387031921668779418966082812344061548383820952344217825395665501716661375714501288943827060290765023058159061371986023135227786972267450557939076478402966408527017886332500166248953452709407847996327077941983761030801439715299274870117145188157316883567537901820126859993294202414577261841397240400868890756177808684957894742339356836904748123705071004116471102053962715016784419032014612276904398798286896215729016844411058528427063551780976111612834396399699520526126038625380834550479291907117099071643971587026037796113862591449863748146241402458638946187167338474673677627854220445268963550032507439764832449121501017315188200939325187978937336094753256531732118391792805711577988589866252405568132564440470731038186121134055756812995442154589924256716520866271064526429009250429868866450643327091281193783392707645823659806485151717170761801/182114806950725047200309211521421568400838067114370362384293625956356544044781658284872860725526728362194223714102492534726669180166471212499172177241632076406363302287430334967669194645188513804941239535189502657575641037607160312330047813667191531056297471972849941350001952443824465272374254433221996493656943093587297338433571630279991920500156760718175100462838859919139779017638635363137220496859298971469549986534617176794850772156013957688443965606300019689419808788416083939593671696823723622932274993410070688320309106822828282180308557773792321626479383579664538510024519698859762292776646027052269671562180774556703331242204026936071605884702187315626178010053660217909403387828846401276832317769115771280551206713338134432131387722176350505377845305701277022049816515179969465581090488182376593470205887414330135707361476590565256036198750156179647146793333892703362785233554184382003460752621983895291562925744474515609425873516666293522936591672156743401455345000907599376856154145285816505333683203710317249614551911453613438553902561735230318389140792857796080685950766259799551656774202978374802337913124824319947541468220059774657418841130292555740316860013011165529687518633824838319039647289292545545081278045697063788073842339132926285483020469692809245734216490470544887426453442217563402770475596808548807621798438907828629396782825520125974961143488534992669395548331348649191841443943633812071211447738641835268067104501156865537023235982398163165280211111793266633227930891410979175531152407704504283409873995982429414907492929549248107994303983532781921623040537461623567813831615801322372104657588483945241824460800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := by norm_num

lemma thresh_lt_gap : (1/2:ℝ)^(50:ℕ) * (1/50 + (0.3678794412:ℝ))
    < (50125/100000000:ℝ) * OnlineZetaJ1Engine.Glo := by
  norm_num [OnlineZetaJ1Engine.Glo]

lemma thresh_lt_side : (1/2:ℝ)^(50:ℕ) * (1/50 + (0.3678794412:ℝ))
    < (21/2000:ℝ) * OnlineZetaJ1Engine.Glo := by
  norm_num [OnlineZetaJ1Engine.Glo]

/-! ## 4. the band assembly -/

theorem zeta_nonzero_band_J1 {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1)
    (htlo : tauIn s.re ≤ s.im) (hthi : s.im ≤ tauOut s.re) :
    riemannZeta s ≠ 0 := by
  -- basic bounds
  have him_lo : (1407:ℝ)/100 ≤ s.im :=
    le_trans (tauIn_ge_1407_100 hs0.le hs1) htlo
  have him_hi : s.im ≤ (1417:ℝ)/100 := by
    have h1 : T02 + R < (1417:ℝ)/100 := by linarith [R_lt_71, T02_eq]
    linarith [tauOut_le_T02_add_R (σ := s.re)]
  -- the denominator is nonzero on the band
  have hden : 1 - (2:ℂ)^(1-s) ≠ 0 :=
    one_sub_two_cpow_ne_zero_band him_lo him_hi
  -- the reflection Gamma bound
  have hGlo : OnlineZetaJ1Engine.Glo ≤ ‖Complex.Gamma s‖ :=
    OnlineZetaJ1Engine.norm_Gamma_lower_J1in hs0 hs1
      (le_trans (t_lo_le_tauIn hs0.le hs1) htlo)
      (le_trans hthi (le_trans (tauOut_le_T02_add_R (σ := s.re)) T02_add_R_le_t_hi))
  -- by contradiction
  by_contra hζ
  -- the engine bound at K = 50
  have hE := OnlineZetaEta6.etaEuler_engine_bound s hs0 hs1 50 hden
  have hsub : riemannZeta s - OnlineZetaEta6.etaEuler s 50 / (1 - (2:ℂ)^(1-s))
      = -(OnlineZetaEta6.etaEuler s 50 / (1 - (2:ℂ)^(1-s))) := by
    rw [hζ]
    ring
  have hM : ‖OnlineZetaEta6.etaEuler s 50 / (1 - (2:ℂ)^(1-s))‖
      ≤ (1/2)^(50:ℕ) * (1/(s.re + (50:ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2:ℂ)^(1-s)‖) := by
    have := hE
    rw [hsub, norm_neg] at this
    exact this
  rw [Complex.norm_div] at hM
  -- clear the denominator: ‖OnlineZetaEta6.etaEuler s 50‖ * ‖Gamma s‖ ≤ (1/2)^50 (1/(σ+50)+e⁻¹)
  have hD : (0:ℝ) < ‖1 - (2:ℂ)^(1-s)‖ := norm_pos_iff.mpr hden
  have hGpos : (0:ℝ) < ‖Complex.Gamma s‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs0)
  have h1 : ‖OnlineZetaEta6.etaEuler s 50‖ * ‖Complex.Gamma s‖
      ≤ (1/2)^(50:ℕ) * (1/(s.re + (50:ℝ)) + Real.exp (-1)) := by
    have hDG : (0:ℝ)
        < ‖1 - (2:ℂ)^(1-s)‖ * ‖Complex.Gamma s‖ := mul_pos hD hGpos
    have h2 := mul_le_mul_of_nonneg_right hM hDG.le
    have hL : (‖OnlineZetaEta6.etaEuler s 50‖ / ‖1 - (2:ℂ)^(1-s)‖)
        * (‖1 - (2:ℂ)^(1-s)‖ * ‖Complex.Gamma s‖)
        = ‖OnlineZetaEta6.etaEuler s 50‖ * ‖Complex.Gamma s‖ := by field_simp
    have hR : ((1/2)^(50:ℕ) * (1/(s.re + (50:ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2:ℂ)^(1-s)‖))
        * (‖1 - (2:ℂ)^(1-s)‖ * ‖Complex.Gamma s‖)
        = (1/2)^(50:ℕ) * (1/(s.re + (50:ℝ)) + Real.exp (-1)) := by field_simp
    rw [hL, hR] at h2
    exact h2
  -- the error numerator is capped by (1/2)^50 (1/50 + e⁻¹ upper bound)
  have hup : (1/2:ℝ)^(50:ℕ) * (1/(s.re + (50:ℝ)) + Real.exp (-1))
      ≤ (1/2:ℝ)^(50:ℕ) * (1/50 + (0.3678794412:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h2 : (1:ℝ)/(s.re + (50:ℝ)) ≤ 1/50 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    have h3 : Real.exp (-1) ≤ (0.3678794412:ℝ) :=
      Real.exp_neg_one_lt_d9.le
    linarith
  -- case split on the sigma position
  by_cases hc1 : s.re ≤ (460937/1000000:ℝ)
  · -- LEFT: re ≤ -21/2000
    have hre := OnlineZetaJ1RelSegL.re_le_neg_targ_seg
      ⟨by linarith, hc1⟩ htlo hthi
    rw [Complex.re_add_im] at hre
    have hEta : (21/2000:ℝ) ≤ ‖OnlineZetaEta6.etaEuler s 50‖ := by
      have h1 := Complex.abs_re_le_norm (OnlineZetaEta6.etaEuler s 50)
      have h2 : |(OnlineZetaEta6.etaEuler s 50).re| = -(OnlineZetaEta6.etaEuler s 50).re :=
        abs_of_nonpos (by linarith)
      linarith
    have hlower : (21/2000:ℝ) * OnlineZetaJ1Engine.Glo
        ≤ ‖OnlineZetaEta6.etaEuler s 50‖ * ‖Complex.Gamma s‖ :=
      mul_le_mul hEta hGlo (by norm_num [OnlineZetaJ1Engine.Glo])
        (by norm_num)
    linarith [h1, hup, thresh_lt_side, hlower]
  · by_cases hc2 : s.re ≤ (531250/1000000:ℝ)
    · -- GAP: im ≥ 5.0125e-4 (split-cell cover)
      have him := OnlineZetaJ1GapImGe2.im_ge_gap2
        ⟨by linarith, by linarith⟩ htlo
        (le_trans hthi tauOut_le_T02_add_R)
      rw [Complex.re_add_im] at him
      have hEta : (50125/100000000:ℝ) ≤ ‖OnlineZetaEta6.etaEuler s 50‖ := by
        have h1 := Complex.abs_im_le_norm (OnlineZetaEta6.etaEuler s 50)
        have h2 : (50125/100000000:ℝ) ≤ (OnlineZetaEta6.etaEuler s 50).im :=
          le_trans elo_dec him
        have h3 : 0 ≤ (OnlineZetaEta6.etaEuler s 50).im := by linarith
        have h4 : |(OnlineZetaEta6.etaEuler s 50).im| = (OnlineZetaEta6.etaEuler s 50).im :=
          abs_of_nonneg h3
        linarith
      have hlower : (50125/100000000:ℝ) * OnlineZetaJ1Engine.Glo
          ≤ ‖OnlineZetaEta6.etaEuler s 50‖ * ‖Complex.Gamma s‖ :=
        mul_le_mul hEta hGlo (by norm_num [OnlineZetaJ1Engine.Glo])
          (by norm_num)
      linarith [h1, hup, thresh_lt_gap, hlower]
    · -- RIGHT: re ≥ +21/2000
      have hre := OnlineZetaJ1RelSegR.re_ge_targ_seg
        ⟨by linarith, by linarith⟩ htlo hthi
      rw [Complex.re_add_im] at hre
      have hEta : (21/2000:ℝ) ≤ ‖OnlineZetaEta6.etaEuler s 50‖ := by
        have h1 := Complex.abs_re_le_norm (OnlineZetaEta6.etaEuler s 50)
        have h2 : 0 ≤ (OnlineZetaEta6.etaEuler s 50).re := by linarith
        have h3 : |(OnlineZetaEta6.etaEuler s 50).re| = (OnlineZetaEta6.etaEuler s 50).re :=
          abs_of_nonneg h2
        linarith
      have hlower : (21/2000:ℝ) * OnlineZetaJ1Engine.Glo
          ≤ ‖OnlineZetaEta6.etaEuler s 50‖ * ‖Complex.Gamma s‖ :=
        mul_le_mul hEta hGlo (by norm_num [OnlineZetaJ1Engine.Glo])
          (by norm_num)
      linarith [h1, hup, thresh_lt_side, hlower]

end OnlineZetaJ1BandNonzero
