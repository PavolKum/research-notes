# Run locally from this directory. No dependency fetch or worker process pool.
$ErrorActionPreference='Stop'
$PSNativeCommandUseErrorActionPreference=$false
if((Get-Location).Path -ne $PSScriptRoot){throw "Run from $PSScriptRoot"}
& .\build.ps1 -Verify
if((Get-FileHash six.gz -Algorithm SHA256).Hash -ne 'fbd9f0c67185e696df84aad121e202141b10af0a492c7c0a060d063436b21626'){throw 'Missing or altered six.gz'}
python -I -B mutations.py
if($LASTEXITCODE){throw 'Fixture creation failed'}
function Confirm-Exclusion([int]$N,[int]$K,[int]$R,[int]$Bits,[string]$FileName) {
    $out=dotnet verify.dll $N $K $R $Bits $FileName
    if($LASTEXITCODE -ne 0 -or $out[0] -notlike 'VERIFIED *'){throw "Failed to verify $FileName $out"}
    $out
}
Confirm-Exclusion 6 3 7 12 six-small.gz
Confirm-Exclusion 15 4 22 22 four.gz
Confirm-Exclusion 14 5 22 22 five.gz
Confirm-Exclusion 15 6 25 25 six.gz
& .\controls.ps1
"All four exclusion files verified and all rejection controls passed."
