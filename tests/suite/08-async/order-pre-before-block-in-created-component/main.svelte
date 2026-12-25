<script>
	import Child from './Child.svelte';

	let count = $state(0);
</script>

<button onclick={() => count++}>{count}</button>

{#if count > 0}<Child {count} />{/if}
