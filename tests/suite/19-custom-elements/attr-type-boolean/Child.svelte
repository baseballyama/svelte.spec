<svelte:options customElement={{ tag: 'ce-t-attr-type-boolean', props: { b: { type: 'Boolean' } } }} />

<script>
	let { b = 'unset' } = $props();
</script>

<p>{JSON.stringify(b)}</p>
