<script>
	let v = $state();
</script>

<div bind:offsetHeight={v}></div>
<svelte:body bind:offsetHeight={v} />
