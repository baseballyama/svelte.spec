<script>
	function f() {
		let v = $state(0);
		console.log(v);
		return () => v;
	}
	function g() {
		let w = $state(0);
		return (x) => x + w;
	}
	let u = $state(0);
	function h(u) {
		return u;
	}
	console.log(f, g, h);
</script>
