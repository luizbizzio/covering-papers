# Builds the whole project with the pinned versions and checks the sources.
# Needs elan (https://github.com/leanprover/elan) in ~/.elan/bin or in PATH.
# lean-toolchain pins Lean, lake-manifest.json pins Mathlib and its dependencies by commit.
param([int]$Threads = 8)
$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
$env:LEAN_NUM_THREADS = "$Threads"
$lake = Join-Path $HOME '.elan\bin\lake.exe'
if (-not (Test-Path $lake)) { $lake = (Get-Command lake).Source }

$manifest = (Get-FileHash lake-manifest.json).Hash
& $lake exe cache get
if ($LASTEXITCODE -ne 0) { throw 'cache get failed' }
$log = & $lake build 2>&1 | ForEach-Object { "$_" }
$code = $LASTEXITCODE
$log | Where-Object { $_ -match 'error|sorry|depends on axioms|Build completed' }
if ($code -ne 0) { throw 'build failed' }
if ((Get-FileHash lake-manifest.json).Hash -ne $manifest) { throw 'lake-manifest.json changed' }

# Source scan. The axiom check inside Axioms.lean is the real test; this one is only a second look.
$bad = Get-ChildItem TripleCoverings -Filter '*.lean' |
  Select-String -Pattern '\bsorry\b|\bnative_decide\b|^\s*axiom\b|\bunsafe\b|debug\.skipKernelTC|implemented_by' |
  Where-Object { $_.Line -notmatch '`sorry`|`native_decide`' }
if ($bad) { $bad; throw 'forbidden word in the sources' }
'OK: build complete, no sorry, no native_decide, no new axiom.'