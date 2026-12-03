<script>
	export let n = 0;
	const a = () => {};
</script>

{#if n > 0}
	<svelte:self n={n - 1} use:a />
{/if}
