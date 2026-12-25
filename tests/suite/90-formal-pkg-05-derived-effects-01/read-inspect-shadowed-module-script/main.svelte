<script module>
	let d = $derived(Object(1));
	function f($inspect) {
		let v = $derived(1);
		$inspect(v);
	}
	f(() => d);
</script>
