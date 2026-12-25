<script>
	function f() {
		let v = $derived(1);
		console.log(v);
		return () => v;
	}
	f();
</script>
