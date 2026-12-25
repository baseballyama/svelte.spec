<svelte:options customElement={{ tag: 'ce-t-props-duplicate-key', props: { a: { type: 'Number', attribute: 'x' }, b: {}, a: { type: 'Boolean' } } }} />

<script>
	let { a, b } = $props();
</script>

<p>{JSON.stringify([a, b])}</p>
