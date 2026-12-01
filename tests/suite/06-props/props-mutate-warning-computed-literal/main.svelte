<script>
	import Child from './Child.svelte';

	let list = $state([0]);
</script>

<Child {list} />
