<script>
	let { depth = 2 } = $props();
</script>

<p style="color: var(--c, black)">{depth}</p>
{#if depth > 0}<svelte:self depth={depth - 1} --c={depth === 2 ? 'red' : null} />{/if}
