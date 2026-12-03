<script>
	let a = $state({ x: 1 });
	function r() {
		a = { x: 2 };
	}
	function f() {
		console.log(a);
	}
</script>
