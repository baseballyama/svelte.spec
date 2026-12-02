<script>
	import Child from './Child.svelte';

	let value = $state('given');
</script>

<button onclick={() => (value = undefined)}>clear</button>
<Child bind:value />
