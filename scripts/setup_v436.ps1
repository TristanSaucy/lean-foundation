# Standalone Lean v4.36.0 + Mathlib v4.36.0 setup and verification runner for lean-foundation/
param(
    [switch]$CoreOnly
)

$ErrorActionPreference = "Stop"
$ProjectRoot = Split-Path -Parent (Split-Path -Parent $MyInvocation.MyCommand.Path)
Set-Location $ProjectRoot

$ElanBin = Join-Path $env:USERPROFILE ".elan\bin"
$env:Path = "C:\Program Files\Git\cmd;C:\Program Files\nodejs;$ElanBin;$env:Path"
$env:CURL_SSL_NO_REVOKE = "1"
$env:GIT_SSL_NO_VERIFY = "true"

Write-Host "=== PhysicsTree Lean v4.36.0 Verification ===" -ForegroundColor Cyan
elan toolchain install leanprover/lean4:v4.36.0

if (-not (Test-Path (Join-Path $ProjectRoot "lake-manifest.json"))) {
    Write-Host "Resolving Mathlib v4.36.0 manifest & precompiled cache ..." -ForegroundColor Cyan
    lake update
}

Write-Host "Building Zero-Axiom Inner Ring (Foundation + foundation-report) ..." -ForegroundColor Cyan
lake build Foundation foundation-report
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

if ($CoreOnly) {
    lake exe foundation-report
} else {
    Write-Host "Building Full Mathlib v4.36.0 Outer Ring (PhysicsTree) ..." -ForegroundColor Cyan
    lake build PhysicsTree
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    Write-Host "Executing Unified Physics Report (Main.lean) ..." -ForegroundColor Cyan
    lake env lean --run Main.lean
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

Write-Host "=== Done ===" -ForegroundColor Green
