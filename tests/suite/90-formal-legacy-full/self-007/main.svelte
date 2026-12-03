<script>
	export let n;
</script>

b{#each Array(2) as _}{#key n}{#if n > -1}b{/if}{/key}{/each}{#key n}{#key n}{#key n}ba{/key}{/key}{/key}{#if n > 0}r<svelte:self n={n - 1} />{/if}
