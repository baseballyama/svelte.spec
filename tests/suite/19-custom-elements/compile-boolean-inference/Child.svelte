<svelte:options customElement={{ props: { open: {}, active: {} } }} />

<script>
	let { open = false, active = true } = $props();
</script>

<p>{JSON.stringify([open, active])}</p>
