<svelte:options customElement={{ tag: 'ce-t-attr-type-string', props: { typed: { type: 'String' } } }} />

<script>
	let { typed, untyped } = $props();
</script>

<p>{JSON.stringify([typed, untyped])}</p>
