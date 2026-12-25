<script>
	let v = $state();
</script>

<div bind:offsetWidth={v}></div>
<svelte:body bind:offsetWidth={v} />
