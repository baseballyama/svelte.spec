<svelte:options runes={true} />

<script>
	let { label } = $props();
</script>

<u>{label}<slot /></u>
