<script>
	import Child from './Child.svelte';
	let visible = true;
</script>

<button on:click={() => (visible = false)}>hide</button>
{#if visible}
	<Child on:play={(e) => console.log('play', e.type)} />
{/if}
