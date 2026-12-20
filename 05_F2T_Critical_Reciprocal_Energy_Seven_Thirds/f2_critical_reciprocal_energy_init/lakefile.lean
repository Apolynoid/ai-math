import Lake
open Lake DSL

package «f2_critical_reciprocal_energy_init» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «F2CriticalInit» where
  roots := #[
    `Char2Decoupling,
    `CartierDeterminantAndDerivative,
    `UFDSquareProductCounting,
    `CarlitzMooreRecurrence,
    `GabidulinTightness,
    `AllTheorems,
    `AxiomAudit
  ]
