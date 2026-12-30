param(
    [string]$ProofsRoot = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path,
    [string[]]$Starts = @(
        'GoogologyProofs.Y.OneIndependent.Final',
        'GoogologyProofs.Y.OneIndependent.Conformance',
        'GoogologyProofs.Y.OneIndependent.Structure.Reconstruct',
        'GoogologyProofs.Y.OneIndependent.Copy.Splice',
        'GoogologyProofs.Y.OneIndependent.Witness.Descent'
    )
)

$ErrorActionPreference = 'Stop'
$map = @{}
Get-ChildItem -LiteralPath $ProofsRoot -Recurse -Filter *.lean | ForEach-Object {
    $rel = $_.FullName.Substring($ProofsRoot.Length + 1)
    $mod = ($rel -replace '\\', '.' -replace '\.lean$', '')
    $map[$mod] = $_.FullName
}

$seen = [System.Collections.Generic.HashSet[string]]::new()
$queue = [System.Collections.Generic.Queue[string]]::new()
foreach ($s in $Starts) { $queue.Enqueue($s) }
$bad = [System.Collections.Generic.List[string]]::new()

while ($queue.Count -gt 0) {
    $m = $queue.Dequeue()
    if (-not $seen.Add($m)) { continue }
    if ($m -match '^(OneY|ZeroY)(\.|$)' -or $m -match '^GoogologyProofs\.OneYTruth(\.|$)') {
        $bad.Add($m)
    }
    if ($map.ContainsKey($m)) {
        foreach ($line in (Get-Content -LiteralPath $map[$m])) {
            if ($line -match '^import\s+(\S+)') {
                $queue.Enqueue($Matches[1])
            }
        }
    }
}

Write-Output "visited=$($seen.Count)"
if ($bad.Count -gt 0) {
    Write-Output "FORBIDDEN=$($bad -join ', ')"
    exit 1
}
Write-Output 'forbidden=none'
exit 0