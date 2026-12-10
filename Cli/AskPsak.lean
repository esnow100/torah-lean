import Cli.AskPsakLib

/-- Executable entrypoint shim delegating to `Cli.AskPsak.mainEntry` (audited in `Tests.AxiomAndShitaAudit`). -/
def main (args : List String) : IO UInt32 :=
  Cli.AskPsak.mainEntry args
