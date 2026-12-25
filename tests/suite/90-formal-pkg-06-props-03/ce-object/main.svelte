<svelte:options customElement={{ tag: 'x-a', shadow: 'none' }} />

<script>
	let { a, ...rest } = $props();
</script>
