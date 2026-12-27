<svelte:options customElement={{ tag: 'x-z', props: { a: {} } }} />

<script>
	let { ...rest } = $props();
</script>

{rest.a}
