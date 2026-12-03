<script>
	import Child from './Child.svelte';

	class Plain {
		inner = { x: 0 };
	}

	let object = $state({ inner: { list: [0] }, plain: new Plain() });
</script>

<Child {object} />
<p>{object.inner.list[0]}</p>
