<svelte:options customElement={{ props: { a: { type: 'Number' } } }} />

<script>
	let { a, ...rest } = $props();
</script>
