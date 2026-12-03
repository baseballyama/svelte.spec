<script>
	export let n;
</script>

{#each Array(0) as _}{n}{/each}{#if n > 0}r<svelte:self n={n - 1} />{/if}
