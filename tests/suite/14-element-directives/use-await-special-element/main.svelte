<script>
	const a = () => {};
	const p = Promise.resolve(1);
</script>

<svelte:window use:a={await p} />
