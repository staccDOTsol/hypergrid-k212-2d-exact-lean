# Changelog

## 2026-12-30T01:44:29Z - Initial release (exact K_{2,1,2} 2D hypergrid spectrum)

- Summary: Published standalone zero-import Lean `4.37.1` proof establishing the complete single-point induced saturation spectrum `sat*([t1] x [t2], K_{2,1,2}) = SAT*([t1] x [t2], K_{2,1,2}) = 2 * (t1 + t2 - 2)` for all `t1, t2 >= 2`, with square corollary `4 * t - 4`.
- Files added: `HypergridK212_2DExact.lean` (`2,006` lines, `105,229` bytes, `97` theorems, SHA-256 `6eaf18e34351efca7d3688892ce572cb2221c575356a4d443303330177a53b1d`), `README.md`, `CHANGELOG.md`, `LICENSE`, `.github/FUNDING.yml`, `SHA256SUMS.txt`.
- Verification status: Independently verified with `lean -DautoImplicit=false` (`0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`/`native_decide`; `19/19` checked theorems strictly within `[propext, Classical.choice, Quot.sound]`); `SHA256SUMS.txt` `5/5 OK`.
