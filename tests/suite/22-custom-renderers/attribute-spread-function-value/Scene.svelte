<svelte:options customRenderer="./renderer.js" />
<script>
	const fn = () => {};
	const props = { fn, b: 2 };
</script>
<box {...props}></box>
