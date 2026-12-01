<script>
	let x = $state({ list: [] });
</script>

{#snippet s(p)}
	<input type="checkbox" bind:checked={p.on} />
{/snippet}

{@render s(x)}
