<svelte:options runes={false} />

<script>
	let x = $state['raw'](0);
</script>

<p>{typeof x}</p>
