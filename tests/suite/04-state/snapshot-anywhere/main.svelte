<script>
	let data = $state({ a: 1 });
	const copy = $state.snapshot(data);
	console.log($state.snapshot(data));
	$state.snapshot(data);
	function save() {
		return JSON.stringify($state.snapshot(data));
	}
</script>

<p title={JSON.stringify($state.snapshot(data))}>{$state.snapshot(data).a} {copy.a} {save()}</p>
