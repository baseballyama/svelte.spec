<script>
	const object = { a: 1 };
	const proxy = $state(object);
	const items = $state([object]);
</script>

<button onclick={() => console.log(proxy === object, items.includes(object))}>compare</button>
