<script module>
	export { a };
</script>

<script>
	const x = 1;
</script>

{#snippet a({ x })}<button onclick={(e) => { const y = x; console.log(e, y); }}>{x}</button>{#each [1] as z, i (z)}{z}{i}{/each}{/snippet}
