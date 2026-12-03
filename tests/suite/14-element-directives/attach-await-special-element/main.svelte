<script>
	const p = Promise.resolve(() => {});
</script>

<svelte:window {@attach await p} />
