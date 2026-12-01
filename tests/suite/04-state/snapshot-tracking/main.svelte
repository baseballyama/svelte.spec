<script>
	const data = $state({ nested: { list: [1] } });
</script>

<button onclick={() => data.nested.list.push(2)}>push</button>
<p>{JSON.stringify($state.snapshot(data))}</p>
