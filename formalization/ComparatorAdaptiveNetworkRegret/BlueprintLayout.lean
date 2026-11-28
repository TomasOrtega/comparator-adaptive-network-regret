import VersoManual

open Lean
open Verso Doc Elab
open Verso.Genre Manual

block_extension Block.blueprintLayout where
  traverse _ _ _ _ := pure none
  toHtml := some fun _ _ _ _ _ => pure .empty
  toTeX := some fun _ _ _ _ _ => pure .empty
  usePackages := ["\\usepackage{etoolbox}"]
  preamble := [
    "\\AtBeginEnvironment{quote}{\\raggedright}",
    "\\hypersetup{pdftitle={Comparator-Adaptive Network Regret: Formalization Blueprint}}",
    "\\setlength{\\headheight}{24pt}",
    "\\makepagestyle{blueprint}\n\\makeoddhead{blueprint}{\\small\\sffamily Comparator-Adaptive Network Regret}{}{\\small\\thepage}\n\\makeevenhead{blueprint}{\\small\\thepage}{\\small\\sffamily Formalization Blueprint}{}\n\\makeoddfoot{blueprint}{}{}{}\n\\makeevenfoot{blueprint}{}{}{}\n\\makeoddhead{headings}{\\small\\sffamily Comparator-Adaptive Network Regret}{}{\\small\\thepage}\n\\makeevenhead{headings}{\\small\\thepage}{\\small\\sffamily Formalization Blueprint}{}\n\\AtBeginDocument{\\pagestyle{blueprint}}"
  ]

@[directive blueprintLayout]
meta def blueprintLayout : DirectiveExpanderOf Unit
  | (), _ => ``(Verso.Doc.Block.other Block.blueprintLayout #[])
