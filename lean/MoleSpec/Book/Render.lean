import VersoManual
import MoleSpec.Book.Contents
import MoleSpec.Book.Style

/-!
# Rendering the book

The `main` of this file writes the book as a static web site. It is run in Lean's interpreter by
`lake exe mole-spec-book`; see `MoleSpec/Book/Main.lean`.
-/

open Verso.Genre Manual

namespace MoleSpec.Book

/-- Where the renderer writes. It puts the site in the subdirectory `html-multi`. -/
def stagingDir : System.FilePath := ".lake" / "build" / "book"

/-- Where the finished site is published, unless `--output` says otherwise. -/
def defaultSiteDir : System.FilePath := "_site"

/-- The rendering options: a multi-page site with one page per chapter. -/
def config : RenderConfig where
  destination := stagingDir
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 1
  extraCss := Std.HashSet.ofList [Style.css]
  sourceLink := some "https://github.com/Moderation-of-unLinkable-Endorsements/internet-drafts"
  issueLink :=
    some "https://github.com/Moderation-of-unLinkable-Endorsements/internet-drafts/issues"

/-- Render the book and move the result to `site`, replacing what was there. -/
def render (site : System.FilePath) : IO UInt32 := do
  let status ← manualMain (%doc MoleSpec.Book.Contents) (options := []) (config := config)
  if status != 0 then
    return status
  let rendered := stagingDir / "html-multi"
  unless ← (rendered / "index.html").pathExists do
    IO.eprintln s!"mole-spec-book: the renderer did not produce {rendered / "index.html"}"
    return 1
  if ← site.pathExists then
    IO.FS.removeDirAll site
  IO.FS.rename rendered site
  IO.println s!"mole-spec-book: wrote {site / "index.html"}"
  return 0

end MoleSpec.Book

/-- Render the book into the directory given by `--output`, by default `_site`. -/
def main : List String → IO UInt32
  | [] => MoleSpec.Book.render MoleSpec.Book.defaultSiteDir
  | ["--output", dir] => MoleSpec.Book.render dir
  | _ => do
    IO.eprintln "usage: mole-spec-book [--output DIR]"
    return 2
