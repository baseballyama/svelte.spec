<script>
	import Child from './Child.svelte';

	let value = $state(undefined);
</script>

<button onclick={() => (value = value === undefined ? { label: 'given' } : undefined)}>toggle</button>
<Child {value} />
