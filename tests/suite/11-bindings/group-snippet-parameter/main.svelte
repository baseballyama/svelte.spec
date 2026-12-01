<script>
	let x = $state([]);
</script>

{#snippet s(p)}
	<input type="checkbox" bind:group={p.list} value="a" />
{/snippet}

{@render s({ list: x })}
