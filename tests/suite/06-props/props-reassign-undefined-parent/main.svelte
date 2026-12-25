<script>
	import Child from './Child.svelte';

	let passed = $state(undefined);
</script>

<Child value={passed} plain={passed} />
<button onclick={() => (passed = 'parent')}>parent</button>
