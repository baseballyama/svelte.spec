<svelte:options customElement={{ tag: 'ce-t-attr-type-number', props: { n: { type: 'Number' } } }} />

<script>
	let { n } = $props();
</script>

<p>{typeof n} {JSON.stringify(n)}</p>
