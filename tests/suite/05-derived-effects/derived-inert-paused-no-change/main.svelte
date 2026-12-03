<script>
	import Child from './Child.svelte';
	let n = $state(1);
	let show = $state(true);
</script>

<button onclick={() => { show = false; }}>hide</button>
{#if show}<Child get={() => n} />{/if}
