<svelte:options customRenderer="pkg" />

<script>
	let { x } = $props();
</script>

<p>{@html x}</p>
