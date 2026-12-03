<svelte:options customElement={{ tag: 'ce-x-da-002', props: { p: { type: 'String' } } }} />

<script>
	let { p } = $props();
</script>

<i>{typeof p}:{String(p)}</i>
