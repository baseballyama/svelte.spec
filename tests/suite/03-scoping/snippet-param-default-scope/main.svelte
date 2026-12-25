<script>
	const a = 'outer';
</script>

{#snippet s({ x = a })}{@const a = 'inner'}<p>{x} {a}</p>{/snippet}

{@render s({})}
