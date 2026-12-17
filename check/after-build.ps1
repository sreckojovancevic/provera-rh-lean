$ErrorActionPreference = 'Continue'
$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"
$env:LEAN_NUM_THREADS = "2"
$repo = 'E:\ALA\grh-lean\grh-compact'
$out = 'E:\ALA\results.log'
"START $(Get-Date)" | Out-File $out
while (Get-Process lake -ErrorAction SilentlyContinue) { Start-Sleep 60 }
Set-Location $repo
"=== final lake build (confirms everything up to date) $(Get-Date)" | Out-File $out -Append
lake build *>&1 | Select-Object -Last 15 | Out-File $out -Append
"BUILD EXIT $LASTEXITCODE" | Out-File $out -Append
"=== PrintAxioms $(Get-Date)" | Out-File $out -Append
lake env lean scripts/PrintAxioms.lean *>&1 | Out-File $out -Append
"=== Check.lean (RiemannHypothesis definition) $(Get-Date)" | Out-File $out -Append
lake env lean E:\ALA\check\Check.lean *>&1 | Out-File $out -Append
"=== leanchecker --fresh Main (replays Main and all its dependencies from scratch) $(Get-Date)" | Out-File $out -Append
lake env leanchecker --fresh Main *>&1 | Select-Object -Last 30 | Out-File $out -Append
"LEANCHECKER EXIT $LASTEXITCODE" | Out-File $out -Append
"DONE $(Get-Date)" | Out-File $out -Append
