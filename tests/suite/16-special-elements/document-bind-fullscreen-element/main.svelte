<script>
	let value = $state('initial');
</script>

<svelte:document bind:fullscreenElement={value} />
<output>{String(value)}</output>
