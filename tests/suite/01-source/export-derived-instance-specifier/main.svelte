<script>
	let count = $state(1);
	const doubled = $derived(count * 2);
	export { doubled };
</script>

<button onclick={() => count++}>{doubled}</button>
