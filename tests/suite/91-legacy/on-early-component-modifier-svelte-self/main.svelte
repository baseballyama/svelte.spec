<script>
	export let depth = 0;
</script>

{#if depth < 1}
	<svelte:self depth={depth + 1} on:ping|once|once={() => {}} />
{/if}
