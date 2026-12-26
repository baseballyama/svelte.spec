<svelte:options customRenderer="./a.js" />
<script>
	let { p } = $props();
</script>
<in-A onping={p}></in-A>
