<script>
	let visible = true;
	let tag = 'video';
</script>

<button on:click={() => (visible = false)}>hide</button>
{#if visible}
	<svelte:element this={tag} on:play={() => console.log('play')} />
{/if}
