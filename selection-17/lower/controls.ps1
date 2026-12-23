$ErrorActionPreference='Stop'
$env:DOTNET_PROCESSOR_COUNT='1'
$env:DOTNET_CLI_TELEMETRY_OPTOUT='1'
$env:DOTNET_TieredCompilation='0'
$env:DOTNET_GCHeapHardLimit='28000000'
$PSNativeCommandUseErrorActionPreference=$false
function Confirm-Rejection([int]$N,[int]$K,[int]$R,[string]$Path) {
    $result=dotnet verify.dll $N $K $R 14 $Path
    if($LASTEXITCODE -ne 1 -or $result[0] -notmatch '^REJECTED (InvalidDataException|EndOfStreamException)') {throw "bad response on $Path $result"}
    if($Path.EndsWith('retagged.bad') -and $result[0] -notmatch 'bad proof at node ([2-9]|[1-9][0-9]+)$'){throw "not an interior failure $Path $result"}
    "$Path -- $($result[0])"
}
foreach($test in 'missing-move','no-claim','uncited','weak-count','truncated','self','invalid-low','invalid-high','skipped','trailing'){
    Confirm-Rejection 6 3 7 "tests/six-$test.bad"
}
Confirm-Rejection 6 3 8 'tests/six-larger-budget.bad'
Confirm-Rejection 6 3 8 'positive.gz'
Confirm-Rejection 15 4 23 'tests/four-retagged.bad'
Confirm-Rejection 14 5 23 'tests/five-retagged.bad'
Confirm-Rejection 15 6 26 'tests/six-retagged.bad'
Confirm-Rejection 15 8 25 'six.gz'
'All 16 rejection checks passed.'
