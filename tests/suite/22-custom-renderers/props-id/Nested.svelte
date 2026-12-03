<svelte:options customRenderer="./renderer.js" />
<script>
	const id = $props.id();
</script>
<box {id}></box>
