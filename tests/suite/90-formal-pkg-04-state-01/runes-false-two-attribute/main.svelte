<svelte:options runes={false} />

<script>
	let x = $state(0, 1);
</script>

<p>{typeof x}</p>
