<svelte:options customRenderer="./a.js" />
<script>
	let { i } = $props();
</script>
two{i}
