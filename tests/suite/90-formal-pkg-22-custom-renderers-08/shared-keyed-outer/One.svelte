<svelte:options customRenderer="./a.js" />
<script>
	let { i, j } = $props();
</script>
{i}{j}<b></b>
