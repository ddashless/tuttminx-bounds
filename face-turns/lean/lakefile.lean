import Lake
open Lake DSL
package tuttminx where
  moreLeancArgs := #["-O3"]
@[default_target]
lean_lib Programs where
  roots := #[`Tuttminx.Defs, `Tuttminx.Engine, `Tuttminx.Data, `Tuttminx.Bits, `Tuttminx.Perm, `Tuttminx.Points, `Tuttminx.Coords, `Tuttminx.Flip, `Tuttminx.Sound, `Tuttminx.Join, `Tuttminx.Parity, `Tuttminx.Bound]
  precompileModules := true

-- The runs and the final theorem. Not precompiled: loading a compiled run would repeat its search.
lean_lib Tuttminx where
  roots := #[`Tuttminx.Main]
  globs := #[.one `Tuttminx.Main, .submodules `Tuttminx.Runs]
