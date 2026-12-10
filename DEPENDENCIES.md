# Dependencies

Lean v4.36.0-rc2 and Mathlib 7bcc5e95ffc0d80d94adc6f17715f224d59d209b are fixed. The full nine-package lock is in lake-manifest.json and [source.json](verification/source.json).

## Bundled companion source

| Directory under vendor | Role |
| --- | --- |
| OrbitalBeta | Boundary classification, coherent mixtures and O–V recovery |
| OrbitalBetaRandomEntire | State, kernel and pure-diagonal interfaces |
| LaguerreGeneral and LaguerrePilot | Laguerre intertwinings and integral identities |
| MatrixBougerol | Finite matrix and chamber identities |
| InverseWishart | Hard-edge limits, exact trace and inverse-Bessel correlations |
| ISDE | Static Hua–Pickrell correlations and principal values |
| CauchyMoments | Cauchy densities and Bessel asymptotics |
| InterlacingDiffusions | Static interlacing and polynomial prerequisites |

Each is a local library resolved by a srcDir entry in the existing TOML configuration. Namespaces and imports are preserved. The root OV library includes the receiving mathematical adapters. No companion repository or binary artifact is needed to compile. Public dependencies require network access on first setup.

Each vendor directory has a SOURCE.json content inventory. Mathematical files are also listed in verification/lean-sources.json. [Notices](THIRD_PARTY_NOTICES.md)
