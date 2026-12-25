<script>
	let v = $state('a'), w = $state('b');
	let el = $state(), f = (x) => x;
	let o = $state({ a: 'a', b: { c: 'c' } });
	const k = { a: 'a' };
</script>

{#snippet s(p)}{#each [1] as x}{#snippet t(q)}{#if q}<input type="radio" value="a" bind:group={p[x]} />{/if}{/snippet}{/each}{/snippet}
