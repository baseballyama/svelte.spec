<script>
	const p = Promise.resolve(() => {});
</script>

<svelte:element this={"div"} {@attach await p} />
