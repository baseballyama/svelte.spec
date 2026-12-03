<svelte:options customRenderer="./renderer.js" />

<script>
	let { label } = $props();
</script>

<box>{label}</box>
