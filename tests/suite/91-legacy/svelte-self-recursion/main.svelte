<script>
	export let depth = 0;
</script>

<span>{depth}</span>
{#if depth < 2}
	<svelte:self depth={depth + 1} />
{/if}
