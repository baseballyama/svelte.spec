<script>
	let count = $state(1);
	let doubled = $derived(await Promise.resolve(count * 2));
</script>

<button onclick={() => count++}>{count}</button>
<p>{doubled}</p>
