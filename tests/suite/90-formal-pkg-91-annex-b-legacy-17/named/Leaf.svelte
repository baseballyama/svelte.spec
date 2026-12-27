<svelte:options runes={true} />

<script>
	let { label } = $props();
</script>

<b>{label}<slot /></b>
