<svelte:options runes />

<script>
	let element;
	let show = $state(true);
</script>

{#if show}
	<div bind:this={element}></div>
{/if}
