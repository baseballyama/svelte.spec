<script>
	let v0 = $state('a');
	let v1 = $state(2);
	let v2 = $state(NaN);
	let v3 = $state(-0);
	let v4 = $state(undefined);
	let g0 = $state('a');
	let g1 = $state(2);
	let g2 = $state(NaN);
	let g3 = $state(0);
	let g4 = $state('2');
</script>

<input type="radio" value={g0} bind:group={v0} />
<input type="radio" value={g1} bind:group={v0} />
<input type="radio" value={g2} bind:group={v0} />
<input type="radio" value={g3} bind:group={v0} />
<input type="radio" value={g4} bind:group={v0} />
<input type="radio" value={g0} bind:group={v1} />
<input type="radio" value={g1} bind:group={v1} />
<input type="radio" value={g2} bind:group={v1} />
<input type="radio" value={g3} bind:group={v1} />
<input type="radio" value={g4} bind:group={v1} />
<input type="radio" value={g0} bind:group={v2} />
<input type="radio" value={g1} bind:group={v2} />
<input type="radio" value={g2} bind:group={v2} />
<input type="radio" value={g3} bind:group={v2} />
<input type="radio" value={g4} bind:group={v2} />
<input type="radio" value={g0} bind:group={v3} />
<input type="radio" value={g1} bind:group={v3} />
<input type="radio" value={g2} bind:group={v3} />
<input type="radio" value={g3} bind:group={v3} />
<input type="radio" value={g4} bind:group={v3} />
<input type="radio" value={g0} bind:group={v4} />
<input type="radio" value={g1} bind:group={v4} />
<input type="radio" value={g2} bind:group={v4} />
<input type="radio" value={g3} bind:group={v4} />
<input type="radio" value={g4} bind:group={v4} />
<input type="radio" bind:group={v0} />
