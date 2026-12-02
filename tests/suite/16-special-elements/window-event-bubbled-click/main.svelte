<script>
	let count = $state(0);
</script>

<svelte:window onclick={() => count++} />
<button>inner</button>
<output>{count}</output>
