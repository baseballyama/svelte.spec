<script>
	let v = $state();
</script>

<div bind:clientHeight={v}></div>
<svelte:body bind:clientHeight={v} />
