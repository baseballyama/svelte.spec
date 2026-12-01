<script>
	let keys = $state([]);
</script>

<svelte:window onkeydown={(e) => keys.push(e.key)} />
<output>{keys.join(',')}</output>
