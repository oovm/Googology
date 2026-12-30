import GoogologyProofs.GrahamCube.GridCase4E

open GoogologyProofs.GrahamCube.Grid
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM do
  let bytes ← IO.FS.readBinFile ((System.FilePath.mk (← Lean.getFileName)).parent.get! / "Grid4.bin")
  replayGrid 4 (include_str "Grid.cnf") bytes 53446321 462339 64515327
