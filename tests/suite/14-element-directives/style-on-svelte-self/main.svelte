<script>
	export let n = 0;
</script>

{#if n > 0}
	<svelte:self n={n - 1} style:color="red" />
{/if}
