<script>
	const a = { id: 'a' };
	const b = { id: 'b' };
	// option values are state proxies of a and b, the bound value is b itself
	let proxied = $state([a, b]);
	let raw = $state.raw(b);
	// option values are a and b themselves, the bound value is a state proxy of b
	const plain = [a, b];
	let proxy = $state(b);
</script>

<select bind:value={raw}>
	{#each proxied as o}
		<option value={o}>{o.id}</option>
	{/each}
</select>
<select bind:value={proxy}>
	{#each plain as o}
		<option value={o}>{o.id}</option>
	{/each}
</select>
<output>{raw.id} {proxy.id}</output>
