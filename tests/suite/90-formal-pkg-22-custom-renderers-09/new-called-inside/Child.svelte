<svelte:options customRenderer="./a.js" />
<script>
	let { b } = $props();
</script>
{b}
