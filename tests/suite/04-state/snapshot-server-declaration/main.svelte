<script>
	const data = $state({ count: 1 });
	const copy = $state.snapshot(data);
	data.count = 2;
</script>

<p>{copy.count} {data.count}</p>
