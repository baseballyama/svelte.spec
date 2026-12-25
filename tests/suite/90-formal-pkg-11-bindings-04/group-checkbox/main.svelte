<script>
	let v0 = $state(['a', 2]);
	let v1 = $state([NaN, -0]);
	let v2 = $state([]);
	let v3 = $state('xay');
	let g0 = $state('a');
	let g1 = $state(2);
	let g2 = $state(NaN);
	let g3 = $state(0);
	let g4 = $state('2');
</script>

<input type="checkbox" value={g0} bind:group={v0} />
<input bind:group={v0} value={g1} type="checkbox" />
<input type="checkbox" value={g2} bind:group={v0} />
<input bind:group={v0} value={g3} type="checkbox" />
<input type="checkbox" value={g4} bind:group={v0} />
<input type="checkbox" value={g0} bind:group={v1} />
<input bind:group={v1} value={g1} type="checkbox" />
<input type="checkbox" value={g2} bind:group={v1} />
<input bind:group={v1} value={g3} type="checkbox" />
<input type="checkbox" value={g4} bind:group={v1} />
<input type="checkbox" value={g0} bind:group={v2} />
<input bind:group={v2} value={g1} type="checkbox" />
<input type="checkbox" value={g2} bind:group={v2} />
<input bind:group={v2} value={g3} type="checkbox" />
<input type="checkbox" value={g4} bind:group={v2} />
<input type="checkbox" value={g0} bind:group={v3} />
<input bind:group={v3} value={g1} type="checkbox" />
<input type="checkbox" value={g2} bind:group={v3} />
<input bind:group={v3} value={g3} type="checkbox" />
<input type="checkbox" value={g4} bind:group={v3} />
<input type="checkbox" bind:group={v0} value="a" />
<input type="checkbox" checked bind:group={v0} id="none" />
