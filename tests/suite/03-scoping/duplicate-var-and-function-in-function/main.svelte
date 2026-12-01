<script>
	function f() {
		var x = 1;
		function x() {}
		return x;
	}
	function g() {
		function y() {}
		var y;
		return y;
	}
</script>

<p>{f()} {typeof g()}</p>
