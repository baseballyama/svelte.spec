<svelte:options runes />

<script>
	let element;
	const p = Promise.resolve(1);
</script>

{#await p then v}
	<div bind:this={element}>{v}</div>
{/await}
