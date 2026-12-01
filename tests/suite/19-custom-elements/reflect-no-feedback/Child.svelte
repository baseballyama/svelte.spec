<svelte:options customElement={{ tag: 'ce-t-reflect-no-feedback', props: { o: { reflect: true, type: 'Object' } } }} />

<script>
	let { o } = $props();
</script>

<p>{o?.a}</p>
