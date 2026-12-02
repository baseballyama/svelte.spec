<script>
	let count = 0;
</script>

<svelte:body on:click|once={() => count += 1} />
<p>{count}</p>
