<script>
	let value = $state(-1);
</script>

<svelte:window bind:innerHeight={value} />
<output>{value}</output>
