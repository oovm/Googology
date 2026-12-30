import GoogologyProofs.GrahamCube.GridReplay

open GoogologyProofs.GrahamCube.Grid
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM do
  let bytes ← IO.FS.readBinFile ((System.FilePath.mk (← Lean.getFileName)).parent.get! / "Grid2.bin")
  replayGrid 2 (include_str "Grid.cnf") bytes

#check Case2.refute
