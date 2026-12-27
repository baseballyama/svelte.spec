<svelte:options runes={false} />

<script>
	export let label = undefined;
</script>

<u>{label}<slot /></u>
