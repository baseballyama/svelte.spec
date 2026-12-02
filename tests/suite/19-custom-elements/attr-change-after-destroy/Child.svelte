<svelte:options customElement={{ tag: 'ce-t-attr-after-destroy', props: { n: { type: 'Number' } } }} />

<script>
	let { n = 0 } = $props();
</script>

<p>{n}</p>
