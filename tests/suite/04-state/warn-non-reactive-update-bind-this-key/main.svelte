<svelte:options runes />

<script>
	let element;
	let k = $state(1);
</script>

{#key k}
	<div bind:this={element}></div>
{/key}
