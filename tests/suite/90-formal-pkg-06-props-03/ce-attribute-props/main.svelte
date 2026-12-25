<svelte:options customElement={{ tag: 'x-a', props: { a: {} } }} />

<script>
	let { a, ...rest } = $props();
</script>
