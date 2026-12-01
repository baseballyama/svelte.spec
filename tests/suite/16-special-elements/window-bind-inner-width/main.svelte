<script>
	let value = $state(-1);
</script>

<svelte:window bind:innerWidth={value} />
<output>{value}</output>
