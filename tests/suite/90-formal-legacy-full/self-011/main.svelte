<script>
	export let n;
</script>

{#key n}{n}{#each Array(0) as _}a{/each}{/key}{n}{#key n}{#if n > -1}<span>a</span>{#each Array(2) as _}a{/each}{:else}{#key n}{n}{/key}{/if}a{/key}{#if n > 0}r<svelte:self n={n - 1} />{/if}
