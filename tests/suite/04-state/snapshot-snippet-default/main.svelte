<script>
	let o = $state({ a: 1 });
</script>

{#snippet s(y = $state.snapshot(o))}<p>{y.a}</p>{/snippet}
{@render s()}
