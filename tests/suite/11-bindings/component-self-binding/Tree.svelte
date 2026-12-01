<script>
	let { depth, value = $bindable() } = $props();
</script>

{#if depth > 0}
	<svelte:self depth={depth - 1} bind:value />
{:else}
	<input bind:value />
{/if}
