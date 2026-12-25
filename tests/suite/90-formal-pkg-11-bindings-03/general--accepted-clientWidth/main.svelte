<script>
	let v = $state();
</script>

<div bind:clientWidth={v}></div>
<svelte:body bind:clientWidth={v} />
