<script>
	export let depth = 0;
	export let max;
</script>

<span>{depth}</span>
{#if depth < max}
	<svelte:self depth={depth + 1} {max} />
{/if}
