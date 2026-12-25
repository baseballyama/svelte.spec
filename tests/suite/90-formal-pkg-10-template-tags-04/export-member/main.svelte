<script module>
	export { a };
</script>

<script>
	const x = 1;
</script>

{#snippet a(o)}{o.x}{#each [1] as x}{x}{/each}{@const y = { x: 2 }}{y.x}{/snippet}
