import GoogologyProofs.GrahamCube.GridWitness

open GoogologyProofs.GrahamCube.Grid
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <| witnesses (include_str "Grid.cnf") (include_str "Grid.wit")
