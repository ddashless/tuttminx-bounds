import Tuttminx.Defs
open Tuttminx
#eval all.bind fun f => (List.range (order f - 1)).map fun k => (List.range 180).map (spin f (k + 1))
#eval (List.range 60).map other
