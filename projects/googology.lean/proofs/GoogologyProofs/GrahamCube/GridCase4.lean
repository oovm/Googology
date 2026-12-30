import GoogologyProofs.GrahamCube.GridCase4G

open GoogologyProofs.GrahamCube.Grid
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM do
  let bytes ← IO.FS.readBinFile ((System.FilePath.mk (← Lean.getFileName)).parent.get! / "Grid4.bin")
  replayGrid 4 (include_str "Grid.cnf") bytes 75673819 592173 85735489

#check Case4.refute
