<script>
	export let n;
</script>

{#each Array(2) as _}{n}{/each}{#key n}{#if n > 0}{#if n > -1}a{/if}{n}{/if}{#each Array(0) as _}{n}{/each}{/key}{#if n > 0}r<svelte:self n={n - 1} />{/if}
