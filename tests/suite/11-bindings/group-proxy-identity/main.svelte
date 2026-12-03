<script>
	const a = { id: 'a' };
	const b = { id: 'b' };
	// group values are state proxies of a and b, the bound value is b itself
	let proxied = $state([a, b]);
	let raw = $state.raw(b);
	// group values are a and b themselves, the bound value is a state proxy of b
	const plain = [a, b];
	let proxy = $state(b);
</script>

{#each proxied as o}
	<input type="radio" class="x" value={o} bind:group={raw} />
{/each}
{#each plain as o}
	<input type="radio" class="y" value={o} bind:group={proxy} />
{/each}
<output>{raw.id} {proxy.id}</output>
