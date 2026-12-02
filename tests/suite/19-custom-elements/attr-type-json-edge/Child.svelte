<svelte:options customElement={{ tag: 'ce-t-json-edge', props: { obj: { type: 'Object' } } }} />

<script>
	let { obj = 'fallback' } = $props();
</script>

<p>{typeof obj} {JSON.stringify(obj)}</p>
