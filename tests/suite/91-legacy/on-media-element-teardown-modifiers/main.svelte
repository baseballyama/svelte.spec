<script>
	let visible = true;
</script>

<button on:click={() => (visible = false)}>hide</button>
{#if visible}
	<video on:play|once={() => console.log('once')} on:pause|capture={() => console.log('capture')} on:volumechange|preventDefault|stopPropagation={() => console.log('prevent')}>
		<source on:pause={() => console.log('source')} />
	</video>
{/if}
