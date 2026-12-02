<svelte:options runes />

<script>
	let element;
	let items = $state([1]);
</script>

{#each items as item}
	<div bind:this={element}>{item}</div>
{/each}
