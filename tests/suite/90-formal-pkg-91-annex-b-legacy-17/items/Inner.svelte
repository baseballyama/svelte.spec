<svelte:options runes={true} />

<script>
	let n = $state('i');
</script>

<i><slot v={n} /></i>
