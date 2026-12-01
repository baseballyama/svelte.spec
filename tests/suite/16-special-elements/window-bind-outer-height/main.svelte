<script>
	let value = $state(-1);
</script>

<svelte:window bind:outerHeight={value} />
<output>{value}</output>
