<svelte:options runes />

<script>
	let { depth = 0, x = $bindable() } = $props();
	const o = $state({ x: null, y: null });
</script>

{#if depth === 0}
	<svelte:self depth={1} bind:x={o.x} />
	<svelte:self depth={1} bind:x={() => o.y, (v) => (o.y = v)} />
{:else}
	<button onclick={() => { x = {}; }}>x</button>
{/if}
