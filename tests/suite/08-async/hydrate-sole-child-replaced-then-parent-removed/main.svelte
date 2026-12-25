<script>
	import Home from './Home.svelte';

	let outer = $state(true);
	let inner = $state(true);
</script>

<button onclick={() => (outer = !outer)}>outer</button>
<button onclick={() => (inner = !inner)}>inner</button>

<div>
	{#if outer}
		{#if inner}
			<Home />
		{/if}
	{/if}
</div>
