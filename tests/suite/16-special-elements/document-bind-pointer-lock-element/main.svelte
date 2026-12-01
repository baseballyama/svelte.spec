<script>
	let value = $state('initial');
</script>

<svelte:document bind:pointerLockElement={value} />
<output>{String(value)}</output>
