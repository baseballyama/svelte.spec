<script>
	let n = $state(5);
	let r = $state(3);
</script>

<input type="number" bind:value={n} />
<input type="range" bind:value={r} min="0" max="10" />
<output>{typeof n}:{String(n)} {typeof r}:{String(r)}</output>
