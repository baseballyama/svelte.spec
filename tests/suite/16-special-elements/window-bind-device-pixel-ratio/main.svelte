<script>
	let value = $state(-1);
</script>

<svelte:window bind:devicePixelRatio={value} />
<output>{value}</output>
