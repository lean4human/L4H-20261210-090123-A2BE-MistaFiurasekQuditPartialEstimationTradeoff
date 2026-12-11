import Target
import D5.S3.Quantum.Measurement.QuditPartialEstimationTradeoff

open D5.S3.Quantum.Measurement.OccupationPartialTransposeSpectral

private theorem portalRF_eq (N d : ℕ) : MistaFiurasek.RF N d = RF N d := by
  rfl

private theorem portalRG_eq (N d : ℕ) : MistaFiurasek.RG N d = RG N d := by
  unfold MistaFiurasek.RG RG
  rw [portalRF_eq] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro N d hN hd G lower upper
  simpa only [portalRF_eq, portalRG_eq] using
    (D5.S3.Quantum.Measurement.QuditPartialEstimationTradeoff.result N d hN hd G lower upper)
