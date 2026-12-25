<script>
	let v = $state.raw(console.log);
	$inspect(1).with(v);
	function f($inspect) {
		let w = $state(0);
		$inspect(w);
	}
</script>
