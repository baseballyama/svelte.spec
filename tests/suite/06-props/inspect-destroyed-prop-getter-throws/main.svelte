<script>
	import List from './List.svelte';

	let data = $state({ things: [{ id: 1 }, { id: 2 }] });
</script>

{#if data}
	<List things={data.things.map((t) => t)} />
{/if}

<button onclick={() => (data = null)}>clear</button>
