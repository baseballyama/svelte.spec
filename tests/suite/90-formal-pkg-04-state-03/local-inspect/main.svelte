<script>
	let v = $state(0);
	let r = $state.raw({});
	$inspect(v, r);
	$inspect([{ v }], v + 1);
	$inspect(v).with(console.log);
	function f() {
		let w = $state(0);
		$inspect(w);
	}
</script>
