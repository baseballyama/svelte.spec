<script>
	export let depth = 0;
	let n = 'a';
</script>

{#if depth < 1}
	<svelte:self depth={depth + 1}><p slot={n}>a</p></svelte:self>
{/if}
