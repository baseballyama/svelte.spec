<svelte:options runes={false} />

<script>
	let x = $state(0);
	$: y = x;
</script>

<p>{y}</p>
