<script>
	import Child from './Child.svelte';

	let value = $state('given');
</script>

<button onclick={() => (value = value === undefined ? 'again' : undefined)}>toggle</button>
<Child {value} />
