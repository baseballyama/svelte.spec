<script>
	function f(a) {
		function a() {}
		return typeof a;
	}
	function g(a) {
		var a;
		return a;
	}
	const h = (a) => {
		var a;
		return a;
	};
</script>

<p>{f(1)} {g(2)} {h(3)}</p>
