<svelte:options customElement={{ tag: 'ce-t-attr-type-boolean', props: { b: { type: 'Boolean' } } }} />

<script>
	let { b } = $props();
</script>

<p>{JSON.stringify(b)}</p>
