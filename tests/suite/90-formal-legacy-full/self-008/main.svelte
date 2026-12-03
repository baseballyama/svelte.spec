<script>
	export let n;
</script>

{n}{n}{#if n > 0}r<svelte:self n={n - 1} />{/if}
