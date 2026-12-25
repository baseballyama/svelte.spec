<script>
	let v = $state('a'), w = $state('b');
	let el = $state(), f = (x) => x;
	let o = $state({ a: 'a', b: { c: 'c' } });
	const k = { a: 'a' };
</script>

{#snippet s(p)}
	{#each p as p}<input type="radio" value="a" bind:group={p.a} />{/each}
	{#if p}{@const q = p}<input type="radio" value="a" bind:group={q.a} />{/if}
	<input type="radio" value="a" bind:group={o[p]} />
	<input bind:value={p.a} />
{/snippet}
