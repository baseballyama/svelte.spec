<script>
	import Child from './Child.svelte';
	let count = $state(0);
</script>

<button onclick={() => count++}>inc</button>
{#if count < 1}
	<Child {count} />
{/if}
