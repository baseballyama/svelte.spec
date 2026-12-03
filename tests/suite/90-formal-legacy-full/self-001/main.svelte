<script>
	export let n;
</script>

<b><span>{#each Array(2) as _}{n}{/each}</span></b>{#key n}{n}b{/key}{#if n > 0}r<svelte:self n={n - 1} />{/if}
