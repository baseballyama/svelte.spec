<svelte:options customElement={{ tag: 'ce-x-da-001', props: { p: { type: 'Number' } } }} />

<script>
	let { p } = $props();
</script>

<i>{typeof p}:{String(p)}</i>
