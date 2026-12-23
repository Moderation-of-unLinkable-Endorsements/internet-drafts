/-!
# `mole-spec-book`

`lake exe mole-spec-book` renders the book as a static web site in `_site/`.

This executable is a launcher. It asks Lake to run `MoleSpec/Book/Render.lean` in Lean's
interpreter, which first builds the modules that file imports, and so typechecks every Lean
snippet in the book. Rendering in the interpreter means the libraries the book describes, and
Mathlib beneath them, are never compiled to native code, which linking the renderer into this
executable would require.
-/

/-- The file whose `main` renders the book, relative to the directory of `lakefile.toml`. -/
def renderFile : System.FilePath := "MoleSpec" / "Book" / "Render.lean"

/-- `mole-spec-book [--output DIR]`: render the book into `DIR`, by default `_site`. -/
def main (args : List String) : IO UInt32 := do
  unless ← renderFile.pathExists do
    IO.eprintln s!"mole-spec-book: cannot find {renderFile}; \
      run this from the directory that contains lakefile.toml"
    return 2
  -- Lake names its own executable in `LAKE` when it runs a program.
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let child ← IO.Process.spawn {
    cmd := lake
    args := #["lean", renderFile.toString, "--", "--run", renderFile.toString] ++ args.toArray
  }
  child.wait
