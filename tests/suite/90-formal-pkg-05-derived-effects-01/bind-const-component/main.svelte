<script>
	let { C } = $props();
	const d = $derived('');
</script>

<C bind:x={d} />
