import Lake
open Lake DSL

package «cube_transference_exact» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «CubeTransferenceExact» where
  roots := #[`CubeTransferenceExact]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]

lean_exe «verify_certs» where
  root := `VerifyCerts
