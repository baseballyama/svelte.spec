<script>
	let { id, depth = 0, nested = null } = $props();
</script>

<p {id}>{id}</p>
{#if depth === 0}<svelte:self id="nested-{id}" depth={1} --rail={nested} />{/if}

<style>
	p { color: var(--rail); }
</style>
