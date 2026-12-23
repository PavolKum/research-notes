param([switch]$Verify,[switch]$Prove)
$ErrorActionPreference='Stop'
if($Verify -eq $Prove){throw 'Choose -Verify or -Prove'}
$env:DOTNET_PROCESSOR_COUNT='1'
$env:DOTNET_CLI_TELEMETRY_OPTOUT='1'
$env:DOTNET_NOLOGO='1'
$env:DOTNET_TieredCompilation='0'
$env:DOTNET_GCHeapHardLimit='28000000'
$sdk=dotnet --list-sdks | Where-Object {$_ -match '^8\.0\.\d+ '} | Select-Object -Last 1
$rt=dotnet --list-runtimes | Where-Object {$_ -match '^Microsoft.NETCore.App 8\.0\.\d+ '} | Select-Object -Last 1
if($sdk -notmatch '^(\S+) \[(.+)\]$'){throw 'Requires .NET SDK 8'}
$compiler=Join-Path $Matches[2] $Matches[1] 'Roslyn/bincore/csc.dll'
if($rt -notmatch 'App (\S+) \[(.+)\]$'){throw 'Requires .NET runtime 8.0.34 or later 8.0 patch'}
$runtime=Join-Path $Matches[2] $Matches[1]
$refs='System.Private.CoreLib','System.Runtime','System.Console','System.Numerics.Vectors','System.Runtime.Intrinsics','System.Collections','System.Diagnostics.Process','System.Diagnostics.TraceSource','System.Threading','System.Linq','System.Memory','System.IO.FileSystem','System.Runtime.Extensions','System.ComponentModel.Primitives','System.IO.Compression'
$r=foreach($ref in $refs){'/r:'+(Join-Path $runtime "$ref.dll")}
$name=if($Verify){'verify'}else{'prove'}
dotnet $compiler /nologo /noconfig /nostdlib /unsafe /optimize /parallel- "/out:$name.dll" @r "$name.cs"
if($LASTEXITCODE){throw 'Compile error'}
