<script>
	let visible = true;
</script>

<button on:click={() => (visible = !visible)}>toggle</button>
{#if visible}
	<audio on:play={() => console.log('play')}></audio>
{/if}
