<script>
	import Child from './Child.svelte';

	const value = await 'ready';
</script>

<Child {value} />
