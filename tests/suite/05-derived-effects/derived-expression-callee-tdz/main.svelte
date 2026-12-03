<script>
	let count = $state(0);
	let d = $derived(format());
	const format = () => 'count ' + count;
</script>

<button onclick={() => count++}>{d}</button>
