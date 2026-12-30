> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Exact Single-Point Induced Saturation Spectrum of the Hourglass Poset K_{2,1,2} in Every 2D Hypergrid

**Lean 4.37.1 machine-checked proof** (zero imports, zero Mathlib, zero Std, zero `set_option`, zero `sorry`, zero `native_decide`, zero errors, zero warnings, standard axioms only) establishing the complete single-point induced saturation spectrum of the hourglass poset `K_{2,1,2}` (`a1, a2 < m < b1, b2` with `a1 || a2` and `b1 || b2`) in **every** 2D hypergrid `[t1] x [t2]` (`t1 >= 2`, `t2 >= 2`):

```
sat*([t1] x [t2], K_{2,1,2}) = SAT*([t1] x [t2], K_{2,1,2}) = 2 * (t1 + t2 - 2)
```

Every duplicate-free induced-`K_{2,1,2}`-saturated subset `F` of `[t1] x [t2]` has the exact same cardinality `2 * (t1 + t2 - 2)`. In particular, for every square hypergrid `[t]^2` (`t >= 2`):

```
sat*([t]^2, K_{2,1,2}) = SAT*([t]^2, K_{2,1,2}) = 4 * t - 4
```

This is strictly distinct from the butterfly poset `K_{2,2}`: an induced-`K_{2,1,2}`-saturated family can contain induced copies of `K_{2,2}` whenever no element of `F` lies strictly between the lower and upper antichains, yet the exact same saturation spectrum holds.

## Proof Overview

The proof runs entirely inside `HypergridK212_2DExact.lean` (`2,006` lines, `105,229` bytes, `97` theorems):

1. **Embedded `V_2` / `Lambda_2` core (Sections 0 to 5):** self-contained proof that every duplicate-free induced-`V_2`-saturated (and dually induced-`Lambda_2`-saturated) subset of `[m1] x [m2]` (`m1, m2 >= 1`) has exact cardinality `m1 + m2 - 1`.
2. **Explicit canonical witness (Section 7):** `k212Witness t1 t2 = {(x, y) : x < 2 or y = 0 or y = t2 - 1}` is duplicate-free, has exact size `2 * (t1 + t2 - 2)`, is `K_{2,1,2}`-free, and every omitted point `z = (x, y)` (`x >= 2`, `1 <= y <= t2 - 2`) forms an induced `K_{2,1,2}` with `(0, y), (1, 0) < (1, y) < z, (1, y + 1)`.
3. **Exact partition (Section 8):** defining `fDn(F) = {p in F : exists b1, b2 in F with p < b1, p < b2, b1 || b2}`, `fUp(F) = {p in F : exists a1, a2 in F with a1 < p, a2 < p, a1 || a2}`, `cNW = (0, t2 - 1)`, and `cSE = (t1 - 1, 0)`, `fDn(F)` and `fUp(F)` are disjoint (else a `K_{2,1,2}` sits at `p`), `cNW, cSE, cTop` lie in `F`, and `no_middle` proves `F = fDn(F) union fUp(F) union {cNW, cSE}` via a single horizontal projection point `q = (x*, p.2)`.
4. **Induced `Lambda_2` and `V_2` saturation (Section 9):** when `z` in `[0, t1 - 2] x [0, t2 - 2]` is inserted into `F` and plays a bottom role in a `K_{2,1,2}` (`z, a2 < m < b1, b2`), both `m` and `a2` already lie in `fDn(F)`, directly yielding an induced `Lambda_2` `(z, a2; m)` in `z :: fDn(F)`. When `z` plays a middle or top role, minimal-rank descent (`exists_fDn_pair_below`) yields `u1, u2` in `fDn(F)` strictly below `z`. Thus `|fDn(F)| = t1 + t2 - 3`, order reversal yields `|fUp(F)| = t1 + t2 - 3`, and summing the disjoint parts gives `|F| = 2 + (t1 + t2 - 3) + (t1 + t2 - 3) = 2 * (t1 + t2 - 2)`.

## Key Theorems

| Theorem | Statement |
| --- | --- |
| `sat_grid2_K212_exact` | For all `t1, t2 >= 2`, `k212Witness t1 t2` is `K_{2,1,2}`-saturated of size `2 * (t1 + t2 - 2)`, and every `K_{2,1,2}`-saturated `F` has size `2 * (t1 + t2 - 2)`. |
| `sat_grid_sq_K212_exact` | Square corollary: for all `t >= 2`, `sat*([t]^2, K_{2,1,2}) = SAT*([t]^2, K_{2,1,2}) = 4 * t - 4`. |
| `k212Witness_isGrid2K212Sat` | `k212Witness t1 t2` is duplicate-free, `K_{2,1,2}`-free, and saturated (`t1, t2 >= 2`). |
| `no_middle` | `F = fDn(F) union fUp(F) union {cNW, cSE}` for every `K_{2,1,2}`-saturated `F`. |
| `fDnBox_isLambda2Sat` | `fDnBox F` is induced-`Lambda_2`-saturated in `[t1 - 1] x [t2 - 1]`. |
| `fDn_length_exact` / `fUp_length_exact` | `|fDn(F)| = |fUp(F)| = t1 + t2 - 3`. |
| `sat_grid2_V2_exact` / `sat_grid2_Lambda2_exact` | Embedded exact single-point spectrum `t1 + t2 - 1` for `V_2` and `Lambda_2` (`t1, t2 >= 1`). |

## Verification

Tested with Lean `4.37.1`:

```sh
lean -DautoImplicit=false HypergridK212_2DExact.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom check (`#print axioms` on `19` checked theorems, including all headline theorems):
- `k212_insert_cases`: `[propext]`
- `k212Witness_nodup`, `fDn_disjoint_fUp`: `[propext, Quot.sound]`
- `sat_grid2_K212_exact`, `sat_grid_sq_K212_exact`, `k212Witness_isGrid2K212Sat`, `k212Witness_length`, `cNW_mem_of_k212Sat`, `cSE_mem_of_k212Sat`, `cTop_mem_of_k212Sat`, `no_middle_col_case`, `no_middle_lt`, `no_middle`, `exists_fDn_pair_below`, `fDnBox_isLambda2Sat`, `fDn_length_exact`, `fUp_length_exact`, `sat_grid2_V2_exact`, `sat_grid2_Lambda2_exact`: `[propext, Classical.choice, Quot.sound]`

No `sorry`, `admit`, `native_decide`, `bv_decide`, `set_option`, custom `axiom`, or external imports are used.

## Files

- `HypergridK212_2DExact.lean`: standalone Lean `4.37.1` proof (`SHA-256: 6eaf18e34351efca7d3688892ce572cb2221c575356a4d443303330177a53b1d`).
- `README.md`: result summary and verification instructions.
- `CHANGELOG.md`: commit history and verification log.
- `LICENSE`: MIT license.
- `.github/FUNDING.yml`: GitHub Sponsors configuration.
- `SHA256SUMS.txt`: SHA-256 checksums for all tracked files.

## Author and License

Jarett Dunn (@staccoverflow). Released under the MIT License.
