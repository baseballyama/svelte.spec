<script>
	let v = $state();
</script>

<div bind:devicePixelContentBoxSize={v}></div>
<svelte:body bind:devicePixelContentBoxSize={v} />
