<svelte:options customRenderer="./renderer.js" />
<script>
	let { msg } = $props();
	console.log('scene script');
</script>
<box>{msg}</box>
