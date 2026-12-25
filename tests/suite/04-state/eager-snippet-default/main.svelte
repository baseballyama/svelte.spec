<script>
	let n = $state(1);
</script>

{#snippet s(y = $state.eager(n))}<p>{y}</p>{/snippet}
{@render s()}
