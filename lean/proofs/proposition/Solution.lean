-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.QuantumChannels.IptPptSquaredEquivalence

open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open D5.S3.Quantum.QuantumChannels.IptPptSquaredEquivalence
open scoped ComplexOrder MatrixOrder

private theorem cdprAmplify_eq {𝕜 : Type} [RCLike 𝕜] {n m r : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜)
    (P : Matrix (Fin n × Fin r) (Fin n × Fin r) 𝕜) :
    CDPRPptIpt.amplify Φ P =
      MatrixMap.kron Φ (LinearMap.id : MatrixMap (Fin r) (Fin r) 𝕜) P := by
  ext a b
  exact (kron_id_apply Φ r P a b).symm

private theorem cdprCompletePositive_iff {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜) :
    CDPRPptIpt.IsCompletelyPositive Φ ↔ MatrixMap.IsCompletelyPositive Φ := by
  change (∀ (r : ℕ) {P : Matrix (Fin n × Fin r) (Fin n × Fin r) 𝕜},
    P.PosSemidef → (CDPRPptIpt.amplify Φ P).PosSemidef) ↔
    (∀ (r : ℕ) {P : Matrix (Fin n × Fin r) (Fin n × Fin r) 𝕜},
      P.PosSemidef →
        (MatrixMap.kron Φ (LinearMap.id : MatrixMap (Fin r) (Fin r) 𝕜) P).PosSemidef)
  simp only [cdprAmplify_eq]

private theorem cdprSep_eq (𝕜 : Type) [RCLike 𝕜] (m r : ℕ) :
    CDPRPptIpt.SEP 𝕜 m r = SEP 𝕜 m r := rfl

private theorem cdprIsEB_iff {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜) :
    CDPRPptIpt.IsEB Φ ↔ IsEB Φ := by
  simp only [CDPRPptIpt.IsEB, IsEB, cdprAmplify_eq, cdprSep_eq]

private theorem cdprChoi_eq {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜) :
    CDPRPptIpt.choi Φ = (MatrixMap.choi_matrix Φ).submatrix Prod.swap Prod.swap := by
  ext a b
  simp [CDPRPptIpt.choi, MatrixMap.choi_matrix, Matrix.submatrix_apply]

private theorem cdprPtFirst_eq {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (C : Matrix (Fin n × Fin m) (Fin n × Fin m) 𝕜) :
    CDPRPptIpt.ptFirst C = ptFirst C := rfl

private theorem cdprIsPPT_iff {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜) :
    CDPRPptIpt.IsPPT Φ ↔ IsPPT Φ := by
  simp only [CDPRPptIpt.IsPPT, IsPPT, cdprCompletePositive_iff, cdprChoi_eq, cdprPtFirst_eq]

private theorem cdprIsIPT_iff {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin m) (Fin m) 𝕜) :
    CDPRPptIpt.IsIPT Φ ↔ IsIPT Φ := by
  simp only [CDPRPptIpt.IsIPT, IsIPT, cdprCompletePositive_iff, cdprChoi_eq, cdprPtFirst_eq]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, CDPRPptIpt.PPT2C, CDPRPptIpt.IPT2, claim,
    PPT2C, IPT2, cdprIsPPT_iff, cdprIsIPT_iff, cdprIsEB_iff] using
    D5.S3.Quantum.QuantumChannels.IptPptSquaredEquivalence.result
