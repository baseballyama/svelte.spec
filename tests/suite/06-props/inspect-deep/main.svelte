<script>
	let object = $state({ nested: { list: [1] } });

	$inspect(object).with((type, value) => {
		console.log(type, JSON.stringify(value));
	});
</script>

<button onclick={() => object.nested.list.push(2)}>push</button>
<button onclick={() => (object.nested.list[0] = 1)}>same</button>
