<svelte:options customRenderer="./z.js" />
<script>
	let { s } = $props();
</script>
y{s}{#if s}{/if}
