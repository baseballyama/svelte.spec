<svelte:options runes={false} />

<script>
	export let label = undefined;
	export let other = undefined;
</script>

<b>{label}{other}<slot /></b>
