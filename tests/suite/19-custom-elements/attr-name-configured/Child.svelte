<svelte:options customElement={{ tag: 'ce-t-attr-name-configured', props: { value: { attribute: 'data-value' } } }} />

<script>
	let { value } = $props();
</script>

<p>{value}</p>
