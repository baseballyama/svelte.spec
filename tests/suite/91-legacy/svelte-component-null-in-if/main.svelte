<script>
	let visible = false;
</script>

{#if visible}<svelte:component this={null} /><p>shown</p>{/if}
<button on:click={() => (visible = !visible)}>toggle</button>
