<svelte:options customElement={{ tag: 'x-a' }} />

<script>
	let { a, ...rest } = $props();
</script>
