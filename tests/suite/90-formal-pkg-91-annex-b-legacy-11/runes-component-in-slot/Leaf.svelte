<svelte:options runes={true} />

<script>
	let { slot, label } = $props();
</script>

<i>{slot}:{label}<slot>-</slot></i>
