<svelte:options customElement={{ tag: 'ce-x-da-006', props: { p: { type: 'Array' } } }} />

<script>
	let { p } = $props();
</script>

<i>{typeof p}:{String(p)}</i>
