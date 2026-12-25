<svelte:options runes={false} />

<script>
	let x = $state(...[0]);
</script>

<p>{typeof x}</p>
