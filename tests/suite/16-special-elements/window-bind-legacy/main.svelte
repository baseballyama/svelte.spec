<script>
	let width;
	let height;
	let ratio;
</script>

<svelte:window bind:innerWidth={width} bind:innerHeight={height} bind:devicePixelRatio={ratio} />
<output>{width}x{height}@{ratio}</output>
