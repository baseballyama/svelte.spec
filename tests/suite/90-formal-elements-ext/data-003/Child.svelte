<svelte:options customElement={{ tag: 'ce-x-da-003', props: { p: {} } }} />

<script>
	let { p } = $props();
</script>

<i>{typeof p}:{String(p)}</i>
