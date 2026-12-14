import VersoBlog
import Site

/-!
# The website of the examples

`lake exe generate-site` writes the site to `_site`.
-/

open Verso Genre Blog Site Syntax

/-- The examples, in the order of the navigation: the path of each page and its title. -/
def examples : List (String × String) := [
  ("rejection/", "Rejection sampling"),
  ("fair-coin/", "Von Neumann’s fair coin"),
  ("polar-method/", "Marsaglia’s polar method"),
  ("reservoir/", "Reservoir sampling"),
  ("gamblers-ruin/", "Gambler’s ruin"),
  ("sequential-test/", "A sequential test that may never stop"),
  ("metropolis-hastings/", "Metropolis–Hastings"),
  ("epsilon-greedy/", "The ε-greedy bandit algorithm"),
  ("gaussian-mechanism/", "The Gaussian mechanism")]

open Output Html Template Theme in
def theme : Theme := { Theme.default with
  primaryTemplate := do
    return html%{
      <html lang="en">
        <head>
          <meta charset="utf-8"/>
          <meta name="viewport" content="width=device-width, initial-scale=1"/>
          <title>{(← param (α := String) "title") ++ " · RandomDo examples"}</title>
          {← builtinHeader}
          <link rel="icon" type="image/svg+xml" href="static/favicon.svg"/>
          <link rel="stylesheet" href="static/style.css"/>
          <script src="static/simulations.js" defer="defer"></script>
          <script src="static/charts.js" defer="defer"></script>
        </head>
        <body>
          <header class="site-header">
            <a class="logo" href="./">RandomDo examples</a>
            <nav>
              <a href="https://github.com/LeanMachineLearning/RandomDoExamples">Source</a>
              <a href="https://github.com/LeanMachineLearning/RandomDo">RandomDo</a>
              <a href="https://leanmachinelearning.org/">Lean Machine Learning</a>
            </nav>
          </header>
          <div class="layout">
            <nav class="sidebar" aria-label="Examples">
              <ul>
                {examples.toArray.map fun (path, title) => html%{<li><a href={path}>{title}</a></li>} }
              </ul>
            </nav>
            <main>
              {← param "content"}
            </main>
          </div>
        </body>
      </html>
    }
  }

def examplesSite : Site := site Site.Front /
  "rejection" Site.Rejection
  "fair-coin" Site.FairCoin
  "polar-method" Site.PolarMethod
  "reservoir" Site.Reservoir
  "gamblers-ruin" Site.GamblersRuin
  "sequential-test" Site.SequentialTest
  "metropolis-hastings" Site.MetropolisHastings
  "epsilon-greedy" Site.EpsilonGreedy
  "gaussian-mechanism" Site.GaussianMechanism
  static "static" ← "static_files"

def main (args : List String) : IO UInt32 :=
  blogMain theme examplesSite (options := args)
