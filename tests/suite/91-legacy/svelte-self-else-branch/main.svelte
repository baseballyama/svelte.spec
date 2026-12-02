<script>
	export let depth = 0;
</script>

<span>{depth}</span>
{#if depth >= 2}
	<b>end</b>
{:else}
	<svelte:self depth={depth + 1} />
{/if}
