<svelte:options customElement={{ tag: 'ce-x-da-004', props: { p: { type: 'Boolean' } } }} />

<script>
	let { p } = $props();
</script>

<i>{typeof p}:{String(p)}</i>
