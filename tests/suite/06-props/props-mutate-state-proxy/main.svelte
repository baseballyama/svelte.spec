<script>
	import Child from './Child.svelte';

	let object = $state({ count: 0 });
</script>

<Child {object} />
<p>{object.count}</p>
