<script>
	export let n;
</script>

{#each Array(0) as _}{#each Array(2) as _}{#key n}c{/key}{/each}{/each}{n}{#if n > 0}r<svelte:self n={n - 1} />{/if}
