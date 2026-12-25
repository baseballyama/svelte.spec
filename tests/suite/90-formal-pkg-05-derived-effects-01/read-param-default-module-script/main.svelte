<script module>
	let d = $derived(Object(1));
	function f(x = d) {
		return x;
	}
	f();
</script>
