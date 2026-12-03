<script>
	let { x } = $props();
	let v = $state();
</script>

<svelte:body bind:paused={v} />
