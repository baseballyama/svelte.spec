<svelte:options customRenderer="./a.js" />
<script>
	let { s } = $props();
</script>
y{s}{#if s}{/if}
