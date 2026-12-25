<script>
	let x = 0, y;
	$: y = x;
</script>

{#snippet s(a = $state.snapshot(1))}{a}{/snippet}
