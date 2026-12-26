<svelte:options customRenderer="./a.js" />
<script>
	let { p } = $props();
</script>
<back onping={p}></back>
