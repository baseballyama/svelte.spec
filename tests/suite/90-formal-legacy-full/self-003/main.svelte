<script>
	export let n;
</script>

{#key n}{n}{/key}{#if n > 0}r<svelte:self n={n - 1} />{/if}
