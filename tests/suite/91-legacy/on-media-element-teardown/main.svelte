<script>
	let visible = true;
</script>

<button on:click={() => (visible = false)}>hide</button>
{#if visible}
	<video on:play={() => console.log('play')}></video>
{/if}
