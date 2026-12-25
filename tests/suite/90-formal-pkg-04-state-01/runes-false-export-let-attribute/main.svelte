<svelte:options runes={false} />

<script>
	export let x = $state(0);
	x = 1;
</script>

<p>{typeof x}</p>
