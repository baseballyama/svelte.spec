<script>
	let value = $state('initial');
</script>

<svelte:document bind:visibilityState={value} />
<output>{String(value)}</output>
