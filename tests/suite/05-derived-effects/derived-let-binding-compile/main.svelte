<script>
	let n = $state('a');
	let d = $derived(n.toUpperCase());
	let { length } = $derived(n);
</script>

<input bind:value={d} />
<input type="number" bind:value={length} />
