<script>
	let { width = $bindable() } = $props();
</script>

<svelte:window bind:innerWidth={width} />
