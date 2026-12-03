<script>
	import Child from './Child.svelte';
	let n = $state(1);
	let show = $state(true);
</script>

<button onclick={() => { show = false; n = 10; }}>hide</button>
{#if show}<Child get={() => n} />{/if}
